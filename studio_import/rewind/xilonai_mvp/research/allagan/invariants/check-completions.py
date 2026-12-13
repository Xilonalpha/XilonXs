"""Independent exact check at s=6 of the displayed optimal completions."""
from collections import Counter
from itertools import combinations, product

def test(s, shape, variant):
    i=0
    blocks=[tuple((j,k) for k in range(s)) for j in range(s)]
    extA,extD=(s,0),(s,1)
    A={(j,0) for j in range(s)}
    D={(j,1) for j in range(s)}
    if shape!='canonical': A.remove((0,0)); A.add(extA)
    if shape=='isolated': D.remove((0,1)); D.add(extD)
    neutral=[tuple(x for x in B if x not in A|D) for B in blocks]
    targets=set(); cover=set()
    for tr in product(*blocks):
        T=frozenset(tr)
        hitsA,hitsD=bool(T&A),bool(T&D)
        if hitsA and hitsD: targets.add(T); cover.add(T)
        if not hitsA and hitsD and extA in A:
            targets.add(T|{extA})
            if shape=='isolated' or tr[0]!=(0,1) or len(T&D)>1:
                cover.add(T-{tr[0]}|{extA})
        if hitsA and not hitsD and extD in D:
            targets.add(T|{extD}); cover.add(T-{tr[0]}|{extD})
        if not hitsA and not hitsD and extA in A and extD in D:
            targets.add(T|{extA,extD})
    cycle=tuple((j+1)%s for j in range(s))
    split=(1,0)+tuple(2+(j-2+1)%(s-2) for j in range(2,s))
    f=cycle if variant==0 else split
    for j in range(s):
        if (j,0) not in A or (j,1) not in D: continue
        coords=[k for k in range(s) if k!=j]
        omit=f[j] if shape=='canonical' else i
        roots={(j,0),(j,1)}
        for rr in product(*(neutral[k] for k in coords)):
            T=frozenset(roots|set(rr)); targets.add(T)
            cover.add(T-{next(x for x in rr if x[0]==omit)})
    special_hist=Counter()
    if shape!='canonical':
        markers={extA,(0,1) if shape=='pendent' else extD}
        ordinary=list(range(1,s)); rare,usual=1,2
        fixed=ordinary[2:]
        a=(0,)*len(fixed)
        b=(1,)*(variant+1)+(0,)*(len(fixed)-variant-1)
        for label in product(range(s-2),repeat=len(fixed)):
            omit=rare if label in {a,b} else usual
            freeze={neutral[k][val] for k,val in zip(fixed,label)}
            for free in neutral[usual if omit==rare else rare]:
                R=frozenset(markers|freeze|{free})
                cover.add(R); special_hist[omit]+=1
            if shape=='pendent':
                targets.update(frozenset(markers|freeze|{u,v})
                    for u,v in product(neutral[rare],neutral[usual]))
    expected=s**s-2*(s-1)**s+(s-2)**s+s*(s-2)**(s-2)
    assert len(cover)==expected==21038
    assert {len(R) for R in cover}=={s}
    assert all(any(frozenset(R) in cover for R in combinations(T,s)) for T in targets)
    print(shape,variant,'covers',len(targets),'minimal targets with',len(cover),'right lists',
          'invariant',Counter(f).most_common() if shape=='canonical' else sorted(special_hist.values()))
    return (sorted(Counter(f).values()) if shape=='canonical' else sorted(special_hist.values()))
for shape in ('canonical','pendent','isolated'):
    assert test(6,shape,0)==test(6,shape,1)
