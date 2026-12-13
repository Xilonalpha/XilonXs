"""Count 5D orbits with exactly four used directions, from fixed 4D counts."""
import json
from itertools import product
from math import comb, factorial, prod, lcm
from functools import lru_cache
from full506 import reps
from orbit_counts import points,cycles,perm_from_parts,states3
q=4
tables={tuple(sorted((a,tuple(b)) for a,b in x['type'])):x['count']
        for x in map(json.loads,open('class-run4d.jsonl'))}
assert len(tables)==190 and all(x is not None for x in tables.values())

def compose(p,h):
    return tuple(p[h[x]] for x in range(len(h)))
def restriction(ax,sig,T):
    T=sorted(T); I={a:i for i,a in enumerate(T)}
    return tuple(I[ax[i]] for i in T),tuple(sig[i] for i in T)
def get_sig(ax,g,n):
    V=points(n,q); ind={v:i for i,v in enumerate(V)}
    return tuple(tuple(V[g[ind[(0,)*j+(z,)+(0,)*(n-j-1)]]][ax[j]] for z in range(q))
                 for j in range(n))
def axis_map(ax,sig):
    n=len(ax);V=points(n,q);ids={x:i for i,x in enumerate(V)}
    o=[]
    for x in V:
        y=[0]*n
        for i in range(n): y[ax[i]]=sig[i][x[i]]
        o.append(ids[tuple(y)])
    return tuple(o)
def power(ax,sig,r):
    n=len(ax);p=tuple(range(n)); t=(tuple(range(q)),)*n
    for _ in range(r):
        t=tuple(compose(sig[p[i]],t[i]) for i in range(n))
        p=compose(ax,p)
    return p,t
def type_key(ax,sig):
    ans=[]
    for O in cycles(ax):
        c=tuple(range(q))
        for i in O:c=compose(sig[i],c)
        ans.append((len(O),tuple(sorted(map(len,cycles(c)),reverse=True))))
    return tuple(sorted(ans))
@lru_cache(None)
def fix_local(ax,sig):
    k=len(ax)
    if k==0:return 0
    if k==1:return 1
    if k==2:return 2 if ax==(0,1) else 0
    if k==4:return tables[type_key(ax,sig)]
    assert k==3
    g=axis_map(ax,sig)
    return sum(all(z[g[x]]==ax[z[x]] for x in range(len(g))) for z in states3(q))

if __name__=='__main__':
    numer=0; denom=0; seen_id=False
    for tp,w,g in reps(4,q):
        ax=perm_from_parts(tuple(a for a,_ in tp)); sig=get_sig(ax,g,4)
        oc=list(cycles(ax))
        for ext_tp,ext_w,ext in reps(1,q):
            fixed=0
            for mask in range(1<<len(oc)):
                T={j for b,O in enumerate(oc) if mask>>b&1 for j in O}
                if not T: continue
                ia,isig=restriction(ax,sig,T)
                oa,osig=restriction(ax,sig,set(range(4))-T)
                outside=axis_map(oa+(len(oa),),osig+(ext,))
                lengths=[len(O) for O in cycles(outside)]
                powerfixed={r:fix_local(*power(ia,isig,r)) for r in set(lengths)}
                fixed+=(-1)**(len(oc)-mask.bit_count())*prod(powerfixed[r] for r in lengths)
            assert fixed>=0
            if g==tuple(range(len(g))) and ext==tuple(range(q)):
                target=25485872**4-4*45**16+6*2**64-4
                assert fixed==target;seen_id=True
                print('identity exactly four labelled, fixed used axes',fixed)
            numer+=w*ext_w*fixed;denom+=w*ext_w
    assert seen_id and denom==factorial(4)*factorial(q)**5 and numer%denom==0
    print('weighted numerator',numer,'denominator',denom)
    print('exactly four directions orbits',numer//denom)
    print('at most four directions orbits',numer//denom+6507097728287017985)
