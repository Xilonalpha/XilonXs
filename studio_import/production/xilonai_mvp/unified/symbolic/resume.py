"""Portable frontier and shard certificates for XILON Symbolic Shifts."""
import argparse
import copy
from hashlib import sha256
import json
from pathlib import Path
import tempfile
from cells import load, module, parse, neg, require, next_step, checked_point, sparse_exact, replay

CAP=25000
def enc(x):return json.dumps(x,ensure_ascii=True,sort_keys=True,separators=(',',':')).encode()
def digest(x):return sha256(enc(x)).hexdigest()

def sides(rows,step):
    a,b=step
    return (rows+[(a,b)], rows+[(neg(a),-b-1)])

def builder(raw,mods):
    n,rows,terms=parse(raw)
    lin,score=mods; visits=0
    def go(rows,choices,depth):
        nonlocal visits
        visits+=1
        if visits>CAP:raise RuntimeError('node cap; resume from a shallower frontier')
        pf=lin.solve(rows,n,budget=20000)
        if pf[0]!='point':return ['empty',pf]
        tag,obj=next_step(terms,choices,score)
        if tag=='score':return ['leaf',obj,pf[1]]
        if depth==0:return ['pending']
        A,B=sides(rows,obj)
        nxt=None if depth is None else depth-1
        return ['branch',go(A,choices+[True],nxt),go(B,choices+[False],nxt)]
    return rows,go

def freeze(raw,mods,depth):
    require(type(depth) is int and 0<=depth<=12,'invalid depth')
    rows,go=builder(raw,mods)
    return dict(format='xilon-resume-1',input_sha256=sha256(raw).hexdigest(),
                tree=go(rows,[],depth))

def walk(raw,mods,tree,initial=None,partial=False):
    n,rows,terms=parse(raw);lin,score=mods
    pending={}; seen=0
    def go(node,rows,choices,path):
        nonlocal seen
        seen+=1
        require(seen<=CAP and type(node) is list and node,'bad subtree')
        op=node[0]
        if op=='empty':
            require(len(node)==2 and lin.replay(rows,n,node[1]) is None,'bad empty certificate')
            return
        tag,obj=next_step(terms,choices,score)
        if op=='pending':
            require(partial and len(node)==1 and tag=='split','invalid or open frontier')
            pending[path]=(rows,choices)
            return
        if op=='leaf':
            require(len(node)==3 and tag=='score' and type(node[1]) is int and node[1]==obj,'bad score')
            checked_point(node[2],rows,n)
            require(sparse_exact(terms,node[2])==obj,'bad weight at witness')
            return
        require(op=='branch' and len(node)==3 and tag=='split','bad or incomplete split')
        A,B=sides(rows,obj)
        go(node[1],A,choices+[True],path+'0');go(node[2],B,choices+[False],path+'1')
    start=(rows,[]) if initial is None else initial
    go(tree,*start,'')
    return pending

def frontier(raw,mods,frozen):
    require(frozen.get('format')=='xilon-resume-1' and frozen['input_sha256']==sha256(raw).hexdigest(),'wrong input or format')
    return walk(raw,mods,frozen['tree'],partial=True)

def worker(raw,mods,frozen,paths):
    f=frontier(raw,mods,frozen)
    require(len(paths)==len(set(paths)) and all(p in f for p in paths),'paths must be distinct and open')
    _,go=builder(raw,mods)
    records=[]
    for p in paths:
        t=go(*f[p],None)
        walk(raw,mods,t,f[p])
        records.append(dict(path=p,tree=t))
    return dict(format='xilon-shard-1',frozen_sha256=digest(frozen),records=records)

def as_graft(t):
    if t[0]=='pending':return [[], 'pending']
    if t[0]=='branch':return [[], ['split',None,None,as_graft(t[1]),as_graft(t[2])]]
    return [[],copy.deepcopy(t)]

def from_graft(t):
    v=t[1]
    if v=='pending':return ['pending']
    if v[0]=='split':return ['branch',from_graft(v[3]),from_graft(v[4])]
    return v

def merge(raw,mods,frozen,shards,graft,complete):
    open_=frontier(raw,mods,frozen); h=digest(frozen)
    covered={}
    for s in shards:
        require(s.get('format')=='xilon-shard-1' and s['frozen_sha256']==h,'shard from different frontier')
        for r in s['records']:
            p=r['path']
            require(type(p) is str and p in open_ and p not in covered,'duplicate, closed or unknown path')
            walk(raw,mods,r['tree'],open_[p])
            covered[p]=r['tree']
    if complete:require(set(covered)==set(open_),'unfinished frontier, no result')
    t=as_graft(frozen['tree'])
    for p in sorted(covered):
        graft(t,tuple(int(b) for b in p),as_graft(covered[p]))
    result=dict(frozen,tree=from_graft(t))
    remaining=frontier(raw,mods,result)
    require(set(remaining)==set(open_)-set(covered),'frontier changed inconsistently')
    if complete:
        cert=dict(format='xilon-cover-1',input_sha256=result['input_sha256'],tree=result['tree'])
        return cert,replay(raw,cert,mods)
    return result,dict(open=sorted(remaining),closed_now=len(covered))

def save(path,value):
    path=Path(path)
    with tempfile.NamedTemporaryFile(dir=path.parent,delete=False) as f:
        f.write(enc(value)+b'\n')
        p=Path(f.name)
    p.replace(path)

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--repo',type=Path,required=True)
    a.add_argument('--spec',type=Path,required=True)
    sub=a.add_subparsers(dest='op',required=True)
    p=sub.add_parser('freeze');p.add_argument('depth',type=int);p.add_argument('out',type=Path)
    p=sub.add_parser('jobs');p.add_argument('frozen',type=Path)
    p=sub.add_parser('worker');p.add_argument('frozen',type=Path);p.add_argument('out',type=Path);p.add_argument('paths',nargs='+')
    p=sub.add_parser('merge');p.add_argument('frozen',type=Path);p.add_argument('out',type=Path);p.add_argument('shards',type=Path,nargs='*');p.add_argument('--partial',action='store_true')
    x=a.parse_args();raw=x.spec.read_bytes();mods=load(x.repo)
    def read(p):return json.loads(p.read_bytes())
    if x.op=='freeze':
        fr=freeze(raw,mods,x.depth);save(x.out,fr); print(enc(dict(open=sorted(frontier(raw,mods,fr)))).decode())
    elif x.op=='jobs':print(enc(dict(open=sorted(frontier(raw,mods,read(x.frozen))))).decode())
    elif x.op=='worker':save(x.out,worker(raw,mods,read(x.frozen),x.paths))
    else:
        g=module('graft_xilon',x.repo/'xilon_sorted_rises/xilon_checkpoint_core.py').graft
        r,status=merge(raw,mods,read(x.frozen),[read(p) for p in x.shards],g,not x.partial)
        save(x.out,r); print(enc(status).decode())
if __name__=='__main__':main()
