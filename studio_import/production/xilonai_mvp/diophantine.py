"""Exact single-equation integer solver using Bezout dimension reduction."""
from math import gcd

def egcd(a,b):
    r,s=abs(a),abs(b); x,y,u,v=1,0,0,1
    while s:
        q=r//s; r,s=s,r-q*s; x,u=u,x-q*u; y,v=v,y-q*v
    return r,x if a>=0 else -x,y if b>=0 else -y

def solve(a,b):
    if not 1<=len(a)<=64 or any(type(x) is not int or x.bit_length()>4096 for x in [*a,b]): raise ValueError('invalid equation')
    d=0; w=[]
    for c in a:
        d,s,t=egcd(d,c); w=[s*x for x in w]+[t]
    if (d==0 and b!=0) or (d and b%d): return {'kind':'divisibility','gcd':d}
    return {'kind':'point','point':[x*(b//d) for x in w] if d else [0]*len(a)}

def verify(a,b,p):
    if p.get('kind')=='point':
        x=p['point']; return len(x)==len(a) and all(type(v) is int for v in x) and sum(c*v for c,v in zip(a,x))==b
    if p.get('kind')=='divisibility':
        d=gcd(*a); return p['gcd']==d and (b%d!=0 if d else b!=0)
    return False
