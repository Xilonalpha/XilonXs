"""Audit the read-only reuse of the original compressed proof-object pool."""
import argparse
import contextlib
import io
import json
import lzma
from pathlib import Path
import tempfile
from cells import module,load,replay

def pack_tree(q):
    if q[0]=='branch':return dict(op='branch',children=[pack_tree(x) for x in q[1:]])
    return dict(leaf=q)

def unpack_tree(q):
    if 'children' in q:return ['branch',*(unpack_tree(x) for x in q['children'])]
    return q['leaf']

def test(root,spec,cert_path):
    cert=json.loads(cert_path.read_bytes())
    raw=spec.read_bytes()
    pool=module('proof_pool_xilon',root/'xilon_omitted_round17/proof_pool17.py')
    original=dict(cert,tree=None,children=[pack_tree(cert['tree'])])
    with tempfile.TemporaryDirectory() as t:
        t=Path(t);source=t/'source.xz';compact=t/'pool.xz';target=t/'out.xz'
        with lzma.open(source,'wt') as f:
            for j in range(2):f.write(json.dumps(dict(original,slot=j))+'\n')
        pool.compact(source,compact); pool.expand(compact,target)
        with lzma.open(target,'rt') as f:
            actual=[json.loads(line) for line in f]
        if actual!=[dict(original,slot=j) for j in range(2)]:raise ValueError('round trip mismatch')
        for q in actual:
            tree=unpack_tree(q['children'][0])
            replay(raw,dict(cert,tree=tree),load(root))
        with lzma.open(compact,'rb') as f:
            lines=f.readlines()
        # Change a payload byte without changing its claimed key.
        lines[1]=lines[1][:-1]+b' '+lines[1][-1:]
        with lzma.open(compact,'wb') as f:f.writelines(lines)
        try:pool.expand(compact,target)
        except ValueError:print('Pool: exact round trip, both proofs replayed; corrupted object refused.')
        else:raise ValueError('tampering accepted')

if __name__=='__main__':
    a=argparse.ArgumentParser()
    for x in ('repo','spec','cert'):a.add_argument(x,type=Path)
    p=a.parse_args();test(p.repo,p.spec,p.cert)
