"""Exact rational elimination with integer rounding; sound incomplete solver."""
from fractions import Fraction
from math import gcd,lcm
from affine import validate

def solve(A,b,n,budget=10000):
    validate(A,b,n)
    if type(budget) is not int or not 1<=budget<=100000: raise ValueError('budget')
    rows=[(tuple(a),v) for a,v in zip(A,b)]; trace=[]
    for j in range(n):
        norm={}
        for a,v in rows:
            d=gcd(*a) or 1; a=tuple(x//d for x in a); v//=d
            norm[a]=min(norm.get(a,v),v)
        rows=list(norm.items())
        if any(not any(a) and v<0 for a,v in rows): return {'status':'CERTIFIED_INFEASIBLE','trace':trace}
        low=[(a,v) for a,v in rows if a[j]<0]; high=[(a,v) for a,v in rows if a[j]>0]; zero=[(a,v) for a,v in rows if not a[j]]
        if len(low)*len(high)+len(zero)>budget: return {'status':'UNRESOLVED','reason':'row budget'}
        trace.append(len(rows)); rows=zero+[(tuple(c[j]*x-a[j]*y for x,y in zip(a,c)),c[j]*v-a[j]*w) for a,v in low for c,w in high]
        if any(x.bit_length()>16384 for a,v in rows for x in (*a,v)): return {'status':'UNRESOLVED','reason':'bit budget'}
    if any(v<0 for a,v in rows): return {'status':'CERTIFIED_INFEASIBLE','trace':trace}
    if all(v>=0 for v in b): return {'status':'WITNESS','point':[0]*n}
    return {'status':'UNRESOLVED','reason':'no integer witness constructed'}

def verify(A,b,n,result,budget=10000):
    if result.get('status')=='WITNESS':
        p=result.get('point'); return isinstance(p,list) and len(p)==n and all(type(x) is int for x in p) and all(sum(x*y for x,y in zip(a,p))<=v for a,v in zip(A,b))
    return result.get('status')=='CERTIFIED_INFEASIBLE' and solve(A,b,n,budget)==result
