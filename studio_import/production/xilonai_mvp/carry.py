"""Exact sparse nonnegative binary carry normalization; no dense exponent grid."""
from collections import Counter
from heapq import heapify, heappop, heappush

def normalize(terms):
    if len(terms)>4096: raise ValueError('term limit')
    counts=Counter()
    for e,c in terms:
        if type(e) is not int or type(c) is not int or c<0 or c.bit_length()>4096: raise ValueError('invalid term')
        if c: counts[e]+=c
    heap=list(counts); heapify(heap); bits=[]
    while heap:
        e=heappop(heap); c=counts.pop(e)
        if c&1: bits.append(e)
        c >>= 1
        if c:
            if e+1 not in counts: heappush(heap,e+1)
            counts[e+1]+=c
    return {'positions':bits,'weight':len(bits)}

def verify(terms,result):
    # Independent sparse expansion of coefficient bits, then pair cancellation.
    from arithmetic import score
    p=result['positions']
    if any(type(e) is not int for e in p) or p!=sorted(set(p)) or result['weight']!=len(p): return False
    return score(list(terms)+[[e,-1] for e in p])['sign']==0
