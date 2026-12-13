"""Bounded exact orbit counting and structural classification."""
from math import factorial, prod
from collections import Counter
from allagan_orbits import partitions, mult, parallel_burnside, conjugacy_type_count

def count(p):
    n=p['dimension']; q=p.get('alphabet',2); kind=p['kind']
    if type(n)!=int or type(q)!=int or not 1<=n<=12 or not 2<=q<=8: raise ValueError('domain')
    if kind=='parallel':
        rows=[[list(l),mult(l),prod(sum(k for k in l if r%k==0)-1 for r in l)] for l in partitions(n)]
        total=sum(w*f for _,w,f in rows); order=factorial(n)
        if total%order: raise ArithmeticError('Burnside divisibility')
        return {'status':'EXACT','count':total//order,'certificate':rows,'group_order':order}
    if kind=='wreath-types':
        # Colored partitions: each cycle length has a multiset of palette types.
        from math import comb
        colors=sum(1 for _ in partitions(q))
        value=sum(prod(comb(colors+m-1,m) for m in Counter(l).values()) for l in partitions(n))
        return {'status':'EXACT','count':value,'palette_types':colors,'group_order':factorial(n)*factorial(q)**n}
    raise ValueError('kind')

def verify(p,r):
    return count(p)==r
