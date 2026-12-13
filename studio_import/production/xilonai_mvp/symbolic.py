"""Exact sparse multivariate integer polynomials; bounded expansion."""
from collections import Counter
from math import prod

def canonical(terms, dimension):
    if type(dimension) is not int or not 0<=dimension<=64 or len(terms)>10000: raise ValueError('size')
    out=Counter()
    for powers,c in terms:
        if len(powers)!=dimension or any(type(e) is not int or e<0 for e in powers) or type(c) is not int: raise ValueError('term')
        out[tuple(powers)]+=c
    return [[list(p),c] for p,c in sorted(out.items()) if c]

def multiply(a,b,n):
    a,b=canonical(a,n),canonical(b,n)
    if len(a)*len(b)>10000: raise ValueError('expansion budget')
    return canonical([[ [x+y for x,y in zip(p,q)],c*d] for p,c in a for q,d in b],n)

def evaluate(terms,point):
    if any(type(x) is not int for x in point): raise ValueError('point')
    terms=canonical(terms,len(point))
    if any(sum(p)>4096 for p,c in terms): raise ValueError('evaluation budget')
    return sum(c*prod(x**e for x,e in zip(point,p)) for p,c in terms)
