"""Cross-check 4D kernels; independent subset IE for exact-four orbits;
and measure the resolved contribution to the five-direction Burnside sum."""
import json, os
from itertools import product
from math import factorial, prod, ceil
from full506 import reps
from orbit_counts import points,cycles,perm_from_parts
from exactly4 import q, restriction,get_sig,axis_map,power,fix_local,tables

a4={r['idx']:r for r in map(json.loads,open('class-run4d.jsonl'))}
b4={r['idx']:r for f in ('class-4d-cross0.jsonl','class-4d-cross.jsonl')
    for r in map(json.loads,open(f))}
assert len(a4)==len(b4)==190
assert all(a4[i]['count']==r['count'] and a4[i]['weight']==r['weight'] for i,r in b4.items())
assert sum(r['weight']*r['count'] for r in a4.values())==6776193024
print('4D Python DP / C++ component DP (transfer identity): all 190 class terms agree')

# Independent outer calculation: ordinary pointwise subset IE,
# retaining the largest invariant set contained in each subset.
# Grid points in the passive axes are traversed directly as tuples.
def restrict_fixed(ax,sig,T):
    T=set(T)
    while {ax[i] for i in T}!=T: T &= {ax[i] for i in T}
    if not T:return 0
    j=sorted(set(range(len(ax)))-T)
    ia,isig=restriction(ax,sig,T)
    pending=set(points(len(j),q)); accum=1
    while pending:
        b=pending.pop(); y=b;length=0
        while True:
            y=tuple(sig[ax.index(i)][y[j.index(ax.index(i))]] for i in j)
            length+=1
            if y==b:break
            pending.remove(y)
        accum*=fix_local(*power(ia,isig,length))
    return accum

N=0;den=0
for tp,w,g in reps(4,q):
    ax=perm_from_parts(tuple(a for a,_ in tp)); sig=get_sig(ax,g,4)
    for _,ew,ext in reps(1,q):
        aux_ax=ax+(4,);aux_sig=sig+(ext,)
        # The fifth direction is not allowed in this count.
        fixed=sum((-1)**(4-b.bit_count())*restrict_fixed(aux_ax,aux_sig,
                  {j for j in range(4) if b>>j&1}) for b in range(16))
        assert fixed>=0
        N+=w*ew*fixed;den+=w*ew
assert N==621396327604231883680758890496 and N%den==0
print('Independent outer IE exactly-four numerator',N,'classes',N//den)

records={r['idx']:r for r in map(json.loads,open(os.environ.get('XILON_5D_LEDGER','class-run3.jsonl')))}
partial=0; double=0; zperiod=0; zsupport=0
for i,(tp,w,g) in enumerate(reps(5,q)):
    r=records[i]; assert r['weight']==w
    axis=perm_from_parts(tuple(a for a,_ in tp));sig=get_sig(axis,g,5)
    sizes=[len(c) for c in cycles(g)]
    if any(not any(k%a==0 for a,_ in tp) for k in sizes):
        zperiod+=1;assert r['count']==0
    # zero at the root of C++ search iff a point orbit has no admissible line orbit
    if r['count']==0 and r['steps']==1:zsupport+=1
    if r['count'] is None:continue
    correction=sum((-1)**(5-b.bit_count())*restrict_fixed(axis,sig,
          {j for j in range(5) if b>>j&1}) for b in range(31))
    count5=r['count']+correction
    assert count5>=0
    partial+=w*count5
    if r['crosscheck_cpp']:double+=w*count5
G=factorial(5)*factorial(4)**5
print('Zero prefilters: periods',zperiod,'root line-orbit support',zsupport)
print('Exactly-five weighted partial numerator',partial,
      'lower bound',-(-partial//G),
      'using independently crosschecked terms only',-(-double//G))
