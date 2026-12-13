"""A small, exact laboratory for bounded-width propositional resolution.

A clause is a frozenset of signed nonzero integer literals. Input is a
finite collection of canonical, non-tautological clauses. Width bounds
every line, including used input clauses. No SAT solver is trusted.
"""
from itertools import combinations, product

def well_formed(c):
    return all(type(x) is int and x != 0 and -x not in c for x in c)

def oracle(f, width):
    """Brute closure, intentionally not using the checker's pairing logic."""
    known = {c for c in f if len(c) <= width}
    while True:
        expanded = set(known)
        for a,b in combinations(known,2):
            for x in a:
                if -x in b:
                    r = (a - {x}) | (b - {-x})
                    if len(r) <= width and all(-u not in r for u in r):
                        expanded.add(r)
        if known == expanded:
            return known
        known = expanded

def compact(closed):
    return frozenset(c for c in closed if not any(d < c for d in closed))

def verify(f, width, cert, max_pairs=None):
    """VERIFIED proves no width-w refutation; UNKNOWN means work ran out."""
    if type(width) is not int or width < 0:
        raise ValueError('width must be a nonnegative integer')
    if max_pairs is not None and (type(max_pairs) is not int or max_pairs < 0):
        raise ValueError('pair budget must be a nonnegative integer')
    if any(not well_formed(c) for c in f):
        raise ValueError('input clauses must be non-tautological with nonzero literals')
    if frozenset() in cert or any(not well_formed(c) or len(c)>width for c in cert):
        return 'REJECTED',0
    def covered(c):
        return any(d <= c for d in cert)
    if any(len(c)<=width and not covered(c) for c in f):
        return 'REJECTED',0
    indexed={}
    for c in cert:
        for x in c:
            indexed.setdefault(x,[]).append(c)
    pairs=0
    for x in sorted(v for v in indexed if v>0 and -v in indexed):
        for a in indexed[x]:
            for b in indexed[-x]:
                if max_pairs is not None and pairs == max_pairs:
                    return 'UNKNOWN',pairs
                pairs+=1
                r=(a-{x}) | (b-{-x})
                if len(r)<=width and well_formed(r) and not covered(r):
                    return 'REJECTED',pairs
    return 'VERIFIED',pairs

def main():
    empty=frozenset()
    clauses=tuple(frozenset(x for x in t if x) for t in product((0,-1,1),(0,-2,2)))
    tested=accepted=refuted=0
    strict=0
    for bits in range(1<<len(clauses)):
        f=[c for i,c in enumerate(clauses) if bits>>i & 1]
        for width in range(3):
            full=oracle(f,width)
            reduced=compact(full)
            status,_=verify(f,width,reduced)
            assert (status=='VERIFIED')==(empty not in full),(f,width,full,status)
            tested+=1
            if empty in full: refuted+=1
            else:
                accepted+=1
                strict+=len(reduced)<len(full)
    c=frozenset
    assert verify([c({1})],1,{c({1})},max_pairs=0)==('VERIFIED',0)
    f=[c({1,2}),c({-1,2})]
    assert verify(f,2,compact(oracle(f,2)),max_pairs=0)==('VERIFIED',0)
    # This nonminimal but valid certificate has work pending at budget zero.
    assert verify(f,2,oracle(f,2),max_pairs=0)==('UNKNOWN',0)
    assert verify(f,2,set(f))[0]=='REJECTED'  # missing the resolvent {2}
    assert verify(f,2,set())[0]=='REJECTED'   # missing input coverage
    assert verify(f,2,{empty})[0]=='REJECTED'
    print(f'PASS: {tested} cases; {accepted} certified non-refutations; {refuted} brute refutations')
    print(f'PASS: strict compaction in {strict} certified cases')
    print('PASS: zero pairs VERIFIED; unexamined pairs UNKNOWN; malformed certificates REJECTED')

if __name__=='__main__':
    main()
