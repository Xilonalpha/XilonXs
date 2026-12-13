"""Generate and replay exact covering trees for positive sparse dyadic sums."""
import importlib.util
import json
from hashlib import sha256
from pathlib import Path
from collections import Counter

class Pending(Exception):pass

def require(v,msg):
    if not v:raise ValueError(msg)

def module(name,p):
    spec=importlib.util.spec_from_file_location(name,p)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def load(root):
    root=Path(root)
    return module('linear_xilon',root/'xilon_proof_engine/linear.py'),module('separation_xilon',root/'xilon_fraction_state/separation.py')

def diff(u,v):return tuple(a-b for a,b in zip(u,v,strict=True))
def neg(u):return tuple(-a for a in u)
def le(form,k):return (form[:-1],k-form[-1])

# A deterministic decision program. Verifier and producer use the same
# coverage convention, but verification replays instead of calling solve.
def next_step(terms,decisions,score):
    cut=score.safe_cut([c for c,_ in terms])
    j=iter(decisions)
    pivot=None
    def ask(u,k):
        nonlocal pivot
        pivot=le(u,k)
        try:return next(j)
        except StopIteration:raise Pending()
    try:
        # Comparison sort with a stable tie-breaking rule.
        order=[]
        for i,(_,a) in enumerate(terms):
            p=len(order)
            while p and not ask(diff(terms[order[p-1]][1],a),0):
                p-=1
            order.insert(p,i)
        gaps=[]
        for i,k in zip(order,order[1:]):
            g=diff(terms[k][1],terms[i][1])
            if not ask(g,cut):
                gaps.append(None)
            else:
                lo,hi=0,cut
                while lo<hi:
                    mid=(lo+hi)//2
                    if ask(g,mid):hi=mid
                    else:lo=mid+1
                gaps.append(lo)
        require(next(j,None) is None,'extra cell choices')
        return 'score',score.score_case([terms[i][0] for i in order],gaps)[1]
    except Pending:
        return 'split',pivot

def parse(raw):
    s=json.loads(raw)
    n=s['dimension']; rows=s['rows']; terms=s['terms']
    require(s['format']=='xilon-shifts-1','format')
    require(type(n) is int and 1<=n<=6,'dimension')
    require(type(rows) is list and len(rows)<=60,'row count')
    require(type(terms) is list and 1<=len(terms)<=12,'term count')
    require(all(type(b) is int and len(a)==n and all(type(v) is int for v in a)
                for a,b in rows),'bad row')
    require(all(type(c) is int and 1<=c<=10**12 and len(a)==n+1 and all(type(v) is int for v in a)
                for c,a in terms),'bad term')
    return n,[(tuple(a),b) for a,b in rows],terms

def checked_point(p,rows,n):
    require(type(p) is list and len(p)==n and all(type(x) is int for x in p),'point')
    require(all(sum(u*v for u,v in zip(a,p))<=b for a,b in rows),'out-of-domain point')

def make(raw,mods,limit=25000):
    n,rows,terms=parse(raw)
    lin,score=mods; visits=0
    def go(rows,choices):
        nonlocal visits
        visits+=1
        if visits>limit:raise RuntimeError('node cap, no result')
        pf=lin.solve(rows,n,budget=20000)
        if pf[0]!='point':return ['empty',pf]
        tag,obj=next_step(terms,choices,score)
        if tag=='score':return ['leaf',obj,pf[1]]
        a,b=obj
        return ['branch',go(rows+[(a,b)],choices+[True]),go(rows+[(neg(a),-b-1)],choices+[False])]
    return {'format':'xilon-cover-1','input_sha256':sha256(raw).hexdigest(),'tree':go(rows,[])}

def replay(raw,cert,mods):
    n,rows,terms=parse(raw)
    lin,score=mods
    require(cert['format']=='xilon-cover-1' and cert['input_sha256']==sha256(raw).hexdigest(),'wrong input digest')
    witness={}; counts=Counter()
    def go(node,rows,choices):
        require(type(node) is list and len(node)>1,'bad tree')
        op=node[0];counts[op]+=1
        require(sum(counts.values())<=25000,'node cap')
        if op=='empty':
            require(len(node)==2 and lin.replay(rows,n,node[1]) is None,'not empty')
            return
        tag,obj=next_step(terms,choices,score)
        if op=='leaf':
            require(tag=='score' and len(node)==3 and type(node[1]) is int and node[1]==obj,'wrong weight leaf')
            checked_point(node[2],rows,n)
            # Independently confirm the witness using a sparse dictionary of
            # carries, with no dense shift even for huge/negative exponents.
            require(sparse_exact(terms,node[2])==obj,'bad attaining witness')
            witness[obj]=node[2]
            return
        require(op=='branch' and tag=='split' and len(node)==3,'incomplete partition')
        a,b=obj
        go(node[1],rows+[(a,b)],choices+[True])
        go(node[2],rows+[(neg(a),-b-1)],choices+[False])
    go(cert['tree'],rows,[])
    return dict(weights=sorted(witness),witnesses=witness,nodes=dict(counts))

def sparse_exact(terms,point):
    import heapq
    q=Counter()
    for c,a in terms:q[sum(x*y for x,y in zip(a,point))+a[-1]]+=c
    queue=list(q);heapq.heapify(queue);w=0
    while queue:
        i=heapq.heappop(queue);c=q.pop(i);w+=c&1
        if c>=2:
            if i+1 not in q:heapq.heappush(queue,i+1)
            q[i+1]+=c//2
    return w

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('action',choices=['make','check'])
    p.add_argument('repository')
    p.add_argument('input',type=Path);p.add_argument('certificate',type=Path)
    a=p.parse_args()
    raw=a.input.read_bytes();m=load(a.repository)
    if a.action=='make':
        c=make(raw,m)
        result=replay(raw,c,m)
        a.certificate.write_text(json.dumps(c,separators=(',',':'))+'\n')
    else:
        result=replay(raw,json.loads(a.certificate.read_bytes()),m)
    print(json.dumps(result,sort_keys=True))
