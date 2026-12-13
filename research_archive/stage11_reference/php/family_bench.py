"""Generate and independently verify bounded-resolution certificates."""
from collections import defaultdict, deque
from itertools import combinations
from json import dump
from pathlib import Path
from lab import verify, well_formed
from strategy_test import game_setup

def encode(c): return tuple(sorted(c))

def indexed(f,w,budget=2_000_000):
    active=set()
    index=defaultdict(set)
    queue=deque()
    proof={}
    pairs=0
    def add(c, parents):
        if c in active or any(frozenset(s) in active for k in range(len(c)) for s in combinations(c,k)):
            return
        supers=set.intersection(*(index[x] for x in c)) if c else set(active)
        for t in supers:
            active.remove(t)
            for x in t: index[x].discard(t)
        if c not in proof: proof[c]=parents
        active.add(c); queue.append(c)
        for x in c: index[x].add(c)
    for c in sorted(f,key=lambda c:(len(c),encode(c))):
        if len(c)<=w: add(c,None)
    stop=frozenset()
    while queue and stop not in active:
        a=queue.popleft()
        if a not in active: continue
        for x in sorted(a):
            if a not in active or stop in active: break
            for b in sorted(index[-x],key=encode):
                if a not in active or stop in active: break
                if b not in active: continue
                if pairs>=budget: return 'UNKNOWN',None,pairs
                pairs+=1
                c=(a-{x})|(b-{-x})
                if len(c)<=w and well_formed(c): add(c,(a,b,x))
    if stop in active:
        used=set()
        def mark(c):
            if c in used:return
            used.add(c); p=proof[c]
            if p is not None:
                mark(p[0]);mark(p[1])
        mark(stop)
        trace=[]
        ids={}
        for c,p in proof.items():
            if c not in used: continue
            ids[c]=len(trace)
            trace.append({'clause':encode(c), 'parents':None if p is None else (ids[p[0]],ids[p[1]],p[2])})
        return 'REFUTED',trace,pairs
    return 'SATURATED',sorted(active,key=encode),pairs

def check_trace(f,w,trace):
    clauses=[]
    for line in trace:
        seq=line['clause']; c=frozenset(seq)
        if len(seq)!=len(c) or len(c)>w or not well_formed(c): return False
        p=line['parents']
        if p is None:
            if c not in f:return False
        else:
            i,j,x=p
            if not (0<=i<len(clauses) and 0<=j<len(clauses)):return False
            a,b=clauses[i],clauses[j]
            if x not in a or -x not in b or (a-{x})|(b-{-x})!=c:return False
        clauses.append(c)
    return bool(clauses) and not clauses[-1]

def php(m,n):
    x=lambda i,j: i*n+j+1
    pos=[frozenset(x(i,j) for j in range(n)) for i in range(m)]
    neg=[frozenset((-x(i,j),-x(k,j))) for j in range(n) for i,k in combinations(range(m),2)]
    return set(pos+neg)

def main():
    out=[]
    for m,n,maxw in ((2,1,3),(3,2,4),(4,3,5)):
        f=php(m,n)
        prior=None
        for w in range(maxw+1):
            status,cert,pairs=indexed(f,w)
            if status=='UNKNOWN':
                print(f'PHP({m},{n}) width {w}: UNKNOWN budget',flush=True)
                break
            game=game_setup(m*n,w)(f)
            assert game==(status=='REFUTED')
            if status=='SATURATED':
                assert verify(f,w,set(cert))[0]=='VERIFIED'
                prior=(w,[encode(c) for c in cert])
                continue
            assert check_trace(f,w,cert)
            assert prior is not None and prior[0]==w-1
            mutation=[dict(l) for l in cert]
            mutation[-1]['parents']=(0,0,1)
            assert not check_trace(f,w,mutation)
            print(f'PHP({m},{n}): {len(f)} clauses, exact width {w}, lower {len(prior[1])} clauses, upper {len(cert)} lines, {pairs} pair attempts',flush=True)
            out.append({'pigeons':m,'holes':n,'width':w,'lower':prior[1],'upper':cert})
            break
    Path('php-results.json').write_text(__import__('json').dumps(out,indent=2)+'\n')

if __name__=='__main__': main()
