"""Verified variable permutation reduction for sparse polynomials."""
from symbolic import canonical
from itertools import permutations
from math import factorial

def permute(terms,p):
    n=len(p)
    if any(type(i) is not int for i in p) or sorted(p)!=list(range(n)): raise ValueError('permutation')
    return canonical([[[e[i] for i in p],c] for e,c in canonical(terms,n)],n)

def orbit(terms,n):
    terms=canonical(terms,n)
    if n>7 or factorial(n)*max(1,len(terms))>200000: return {'status':'UNRESOLVED'}
    best=None; witness=None; stabilizer=0
    for p in permutations(range(n)):
        image=permute(terms,p)
        if image==terms: stabilizer+=1
        if best is None or image<best: best,witness=image,list(p)
    return {'status':'EXACT','canonical':best,'permutation':witness,'orbit_size':factorial(n)//stabilizer,'stabilizer_size':stabilizer}

def verify(terms,n,result):
    if result.get('status')!='EXACT': return False
    try: return permute(terms,result['permutation'])==result['canonical'] and orbit(terms,n)==result
    except (ValueError,KeyError,TypeError): return False
