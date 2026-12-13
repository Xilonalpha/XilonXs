from collections import Counter
from itertools import permutations, product
from math import factorial, prod

def partitions(n, top=None):
    if n==0:
        yield (); return
    for a in range(min(n,n if top is None else top),1-1,-1):
        for rest in partitions(n-a,a): yield (a,)+rest

def perm_from_parts(parts):
    p=[]; start=0
    for r in parts:
        p.extend(range(start+1,start+r)); p.append(start); start+=r
    return tuple(p)

def mult(parts):
    return factorial(sum(parts))//prod(r**m*factorial(m) for r,m in Counter(parts).items())

def points(n,q): return list(product(range(q),repeat=n))

def cycles(p):
    seen=set()
    for x in range(len(p)):
        if x in seen: continue
        cyc=[]
        while x not in seen:
            seen.add(x); cyc.append(x); x=p[x]
        yield cyc

def representatives(n,q):
    # For each labelled axis cycle its palette product is uniform.
    # Palette products conjugate within S_q give conjugate grid actions.
    V=points(n,q); index={p:i for i,p in enumerate(V)}
    pal=[(perm_from_parts(lam),mult(lam)) for lam in partitions(q)]
    for lam in partitions(n):
        axis=perm_from_parts(lam); ac=list(cycles(axis))
        for products in product(pal,repeat=len(ac)):
            m=mult(lam); sig=[tuple(range(q)) for _ in range(n)]
            for c,(p,w) in zip(ac,products):
                sig[c[-1]]=p; m*=w*factorial(q)**(len(c)-1)
            g=[]
            for x in V:
                y=[0]*n
                for i in range(n): y[axis[i]]=sig[i][x[i]]
                g.append(index[tuple(y)])
            yield m,axis,tuple(g)

def two_orbits(n,q):
    num=0; weights=0
    for w,_,g in representatives(n-2,q):
        r=list(map(len,cycles(g)))
        num+=w*(1<<len(r))*(1+all(a%2==0 for a in r)); weights+=w
    assert weights==factorial(n-2)*factorial(q)**(n-2)
    assert num%(2*weights)==0
    return num, num//(2*weights)

def states3(q):
    V=points(3,q)
    s={tuple(i for _ in V) for i in range(3)}
    for k in range(3):
        i,j=(a for a in range(3) if a!=k)
        for mask in range(1,(1<<q)-1):
            s.add(tuple(i if mask>>x[k]&1 else j for x in V))
    return sorted(s)

def three_orbits(n,q):
    states=states3(q); ix={x:i for i,x in enumerate(states)}
    ext=[(w,list(map(len,cycles(g)))) for w,_,g in representatives(n-3,q)]
    num=0; weights=0; idcheck=False
    for w,axis,g in representatives(3,q):
        act=[]
        for d in states:
            e=[0]*len(g)
            for x in range(len(g)): e[g[x]]=axis[d[x]]
            act.append(ix[tuple(e)])
        masks=[sum(1<<j for j in set(d)) for d in states]
        def orbmask(O):
            mask=0
            for x in O: mask |= masks[x]
            return mask
        meta=[(len(O),orbmask(O)) for O in cycles(act)]
        for wt,sz in ext:
            totals=Counter(sz)
            fixed=0
            for S in range(8):
                sub=prod(sum(d for d,m in meta if r%d==0 and m&~S==0)**e
                         for r,e in totals.items())
                fixed+=(-1)**(3-S.bit_count())*sub
            assert fixed>=0
            if g==tuple(range(len(g))) and all(r==1 for r in sz):
                assert fixed==len(states)**len(sz)-3*(1<<q)**len(sz)+3
                idcheck=True
            num+=w*wt*fixed; weights+=w*wt
    assert idcheck and weights==factorial(3)*factorial(n-3)*factorial(q)**n
    assert num%weights==0
    return num,num//weights

def parallel_burnside(s):
    num=0
    for lam in partitions(s):
        # For a source cycle of length r, f(x) lies in Fix(pi^r).
        # Exclude f(x)=x (one choice, not r), chosen once per source cycle.
        num+=mult(lam)*prod(sum(k for k in lam if r%k==0)-1 for r in lam)
    assert num%factorial(s)==0
    return num//factorial(s)

def parallel_bruteforce(s):
    perms=list(permutations(range(s)))
    seen=set(); count=0
    for f in product(*(tuple(y for y in range(s) if y!=x) for x in range(s))):
        if f in seen: continue
        count+=1
        for pi in perms:
            g=[0]*s
            for x in range(s): g[pi[x]]=pi[f[x]]
            seen.add(tuple(g))
    assert len(seen)==(s-1)**s
    return count

if __name__=='__main__':
    a,b=two_orbits(5,4); c,d=three_orbits(5,4)
    print('s=6 q=4 n=5 at most 2 directions: numerator',a,'classes',b)
    print('s=6 q=4 n=5 exactly 3 directions: numerator',c,'classes',d)
    print('s=6 each noncanonical family at most 3 directions:',b+d)
    assert (b,d)==(111232040422718,6506986496246595267)
    for s in range(2,9):
        n=parallel_burnside(s)
        if s<=6: assert n==parallel_bruteforce(s)
        print('canonical parallel',s,n)

def conjugacy_type_count(n,q):
    # For equal axis-cycle lengths only the multiset of palette monodromy
    # cycle types matters. Label q conjugacy types by integer partition.
    pal=list(partitions(q))
    keys={tuple(sorted(zip(axes,colors)))
          for axes in partitions(n) for colors in product(pal,repeat=len(axes))}
    return len(keys)

if __name__=='__main__':
    assert conjugacy_type_count(5,4)==506
    print('full effective group q=4,n=5:',factorial(4)**5*factorial(5),
          'elements;',conjugacy_type_count(5,4),'wreath-product conjugacy classes')
