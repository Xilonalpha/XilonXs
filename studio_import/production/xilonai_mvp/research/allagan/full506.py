"""Reproducible bounded exact count of wreath-conjugacy representatives."""
import argparse,json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement,product
from math import factorial,prod
from orbit_counts import points,cycles,partitions,perm_from_parts,mult

def reps(n,q):
    V=points(n,q); ids={x:i for i,x in enumerate(V)}
    pal=list(partitions(q)); G=factorial(n)*factorial(q)**n
    for ax in partitions(n):
        k=Counter(ax)
        p=perm_from_parts(ax)
        c=list(cycles(p)); r=sorted(k,reverse=True)
        for alph in product(*(combinations_with_replacement(range(len(pal)),k[a]) for a in r)):
            types=tuple((a,pal[z]) for a,zs in zip(r,alph) for z in zs)
            denom=prod(factorial(freq)*(a*(factorial(q)//mult(pat)))**freq
                       for (a,pat),freq in Counter(types).items())
            assert G%denom==0
            sig=[tuple(range(q)) for _ in range(n)]
            for O,(_,pat) in zip(c,types): sig[O[-1]]=perm_from_parts(pat)
            out=[]
            for x in V:
                y=[0]*n
                for i in range(n): y[p[i]]=sig[i][x[i]]
                out.append(ids[tuple(y)])
            yield types,G//denom,tuple(out)

def gridlines(n,q):
    V=points(n,q); ids={x:i for i,x in enumerate(V)}
    return tuple(tuple(ids[z[:i]+(c,)+z[i:]] for c in range(q))
       for i in range(n) for z in product(range(q),repeat=n-1))

def get_problem(q,L,g):
    lineidx={l:i for i,l in enumerate(L)}
    gl=[lineidx[tuple(sorted(g[x] for x in l))] for l in L]
    p=list(cycles(g)); pid={x:i for i,O in enumerate(p) for x in O}
    masks=[]
    for O in cycles(gl):
        union={v for i in O for v in L[i]}
        if len(union)!=q*len(O): continue
        masks.append(sum(1<<j for j in {pid[x] for x in union}))
    return list(map(len,p)),masks

def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1

class Limit(Exception):pass

def count_dp(n,cols,limit):
    at=[Counter() for _ in range(n)]
    for m in cols:
        for i in bits(m): at[i][m]+=1
    nodes=0
    @lru_cache(None)
    def f(U):
        nonlocal nodes
        nodes+=1
        if nodes>limit:raise Limit
        if not U: return 1
        best=None
        for i in bits(U):
            options=[(m,k) for m,k in at[i].items() if m&U==m]
            if not options:return 0
            if best is None or len(options)<len(best):best=options
            if len(best)==1:break
        return sum(k*f(U^m) for m,k in best)
    try:return f((1<<n)-1),nodes
    except Limit:return None,nodes

def count_dlx(n,cols,limit):
    # Independent Algorithm X with column incidence (no memoization).
    rows=[tuple(bits(m)) for m in cols]
    at={i:set() for i in range(n)}
    for j,row in enumerate(rows):
        for i in row: at[i].add(j)
    nodes=0
    def solve():
        nonlocal nodes
        nodes+=1
        if nodes>limit:raise Limit
        if not at: return 1
        i=min(at,key=lambda j:(len(at[j]),j))
        total=0
        for r in sorted(at[i]):
            changes=[]
            for j in rows[r]:
                pool=at.pop(j)
                changes.append((j,pool))
                for rr in pool:
                    for k in rows[rr]:
                        if k in at:at[k].remove(rr)
            total+=solve()
            for j,pool in reversed(changes):
                at[j]=pool
                for rr in pool:
                    for k in rows[rr]:
                        if k in at:at[k].add(rr)
        return total
    try:return solve(),nodes
    except Limit:return None,nodes

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--n',type=int,default=5);a.add_argument('--q',type=int,default=4)
    a.add_argument('--limit',type=int,default=800)
    a.add_argument('--ind-limit',type=int,default=6000)
    a.add_argument('--only',type=int,nargs='*')
    a.add_argument('--resume')
    v=a.parse_args(); n,q=v.n,v.q
    prior={r['idx']:r for r in map(json.loads,open(v.resume))} if v.resume else {}
    L=gridlines(n,q); mass=0; span=0; done=0; dual=0; sum_=0
    for i,(type_,weight,g) in enumerate(reps(n,q)):
        span+=1; mass+=weight
        if v.only and i not in v.only:continue
        sizes,m=get_problem(q,L,g)
        if i in prior and prior[i]['count'] is not None and prior[i]['independent']:
            d=prior[i]; assert d['weight']==weight and d['cols']==len(m)
        else:
            c,steps=count_dp(len(sizes),m,v.limit)
            c2,steps2=(count_dlx(len(sizes),m,v.ind_limit) if c is not None else (None,0))
            assert c2 is None or c==c2,(i,c,c2)
            d=dict(idx=i,type=type_,weight=weight,points=len(sizes),cols=len(m),
                   count=c,steps=steps,independent=c2 is not None,ind_steps=steps2)
        if d['count'] is not None:
            done+=1;sum_+=weight*d['count']
            dual+=d['independent']
        print(json.dumps(d),flush=True)
    assert mass==factorial(n)*factorial(q)**n
    import sys
    print(dict(classes=span,weight=mass,solved=done,independent=dual,partial_numerator=sum_),file=sys.stderr)
if __name__=='__main__':main()
