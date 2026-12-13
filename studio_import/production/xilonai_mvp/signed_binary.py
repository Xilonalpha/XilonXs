"""Exact signed dyadic sums as disjoint runs of one bits, without dense gaps."""
from collections import Counter
from heapq import heapify, heappop, heappush

def runs(terms):
    if len(terms)>4096: raise ValueError('term limit')
    counts=Counter()
    for e,c in terms:
        if type(e) is not int or type(c) is not int or c.bit_length()>4096: raise ValueError('invalid term')
        if c: counts[e]+=c
    def scan(counts):
        heap=list(counts); heapify(heap); out=[]; carry=0; pos=None
        def add(a,b):
            if a>b:return
            if out and out[-1][1]+1==a:out[-1][1]=b
            else:out.append([a,b])
        while heap:
            e=heappop(heap)
            if pos is not None:
                while pos<e and carry not in (0,-1):
                    if carry&1:add(pos,pos)
                    carry//=2;pos+=1
                if carry==-1:add(pos,e-1)
            carry+=counts[e]
            if carry&1:add(e,e)
            carry//=2;pos=e+1
        if carry<0:return None
        while carry:
            if carry&1:add(pos,pos)
            carry//=2;pos+=1
        return out
    out=scan(counts);sign=1
    if out is None:out=scan({e:-c for e,c in counts.items()});sign=-1
    return {'sign':sign if out else 0,'runs':out,'weight':sum(b-a+1 for a,b in out)}

def verify(terms,result):
    # Each run [a,b] equals 2**(b+1)-2**a. Check via sparse signed carry.
    try:
        s=result['sign']; r=result['runs']; w=result['weight']
        if type(s) is not int or s not in (-1,0,1) or type(w) is not int or bool(r)!=bool(s):return False
        prev=None; delta=Counter()
        for e,c in terms:
            if type(e) is not int or type(c) is not int:return False
            delta[e]+=c
        for a,b in r:
            if type(a) is not int or type(b) is not int or a>b or (prev is not None and a<=prev+1):return False
            prev=b;delta[a]+=s;delta[b+1]-=s
        if w!=sum(b-a+1 for a,b in r):return False
        # Zero test by exact divisibility across gaps, independent of run construction.
        acc=0;prev=None
        for e,c in sorted(delta.items()):
            if prev is not None and acc:
                gap=e-prev
                if gap>abs(acc).bit_length() or acc%(1<<gap):return False
                acc//=1<<gap
            acc+=c;prev=e
        return acc==0
    except (TypeError,ValueError,KeyError):return False
