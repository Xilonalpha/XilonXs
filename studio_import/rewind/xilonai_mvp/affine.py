"""Integer equality systems via unimodular elimination (Bezout method)."""
from diophantine import egcd
from math import gcd

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def validate(A,b,n):
    if type(n) is not int or not 1<=n<=64 or len(A)!=len(b) or len(A)>1024: raise ValueError('dimensions')
    if any(len(r)!=n for r in A) or any(type(v) is not int or v.bit_length()>4096 for v in [*b,*(v for r in A for v in r)]): raise ValueError('invalid rows')
def reduce_system(A,b,n):
    validate(A,b,n)
    x=[0]*n; B=[[int(i==j) for i in range(n)] for j in range(n)]; trace=[]
    for i,(a,rhs) in enumerate(zip(A,b)):
        c=[dot(a,v) for v in B]; r=rhs-dot(a,x); d=gcd(*c)
        if not d:
            if r: return {'kind':'contradiction','row':i,'gcd':0,'rhs':r,'trace':trace}
            continue
        if r%d: return {'kind':'contradiction','row':i,'gcd':d,'rhs':r,'trace':trace}
        p=next(j for j,v in enumerate(c) if v); c[0],c[p]=c[p],c[0]; B[0],B[p]=B[p],B[0]
        for j in range(1,len(c)):
            if not c[j]: continue
            g,s,t=egcd(c[0],c[j]); u,v=B[0],B[j]
            B[0]=[s*k+t*l for k,l in zip(u,v)]; B[j]=[-(c[j]//g)*k+(c[0]//g)*l for k,l in zip(u,v)]; c[0],c[j]=g,0
        k=r//c[0]; x=[u+k*v for u,v in zip(x,B.pop(0))]; trace.append(i)
        if any(v.bit_length()>16384 for v in [*x,*(v for row in B for v in row)]): raise OverflowError('resource limit')
    return {'kind':'point','point':x,'basis':B,'trace':trace}
def verify(A,b,n,cert):
    # Deterministic replay reconstructs the complete integer lattice.
    expected=reduce_system(A,b,n)
    return cert==expected and (cert['kind']!='point' or (all(dot(a,cert['point'])==r for a,r in zip(A,b)) and all(dot(a,v)==0 for a in A for v in cert['basis'])))
