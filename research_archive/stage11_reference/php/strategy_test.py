"""Cross-check via a partial-assignment game, without resolution in the oracle."""
from itertools import combinations, product
from lab import verify, oracle, compact

def game_setup(n,w):
    states=[s for s in product((-1,0,1), repeat=n) if sum(x!=0 for x in s)<=w+1]
    index={s:i for i,s in enumerate(states)}
    def change(s,j,v): return s[:j]+(v,)+s[j+1:]
    actions=[]
    for s in states:
        forget=[index[change(s,j,0)] for j,x in enumerate(s) if x]
        ask=[(index[change(s,j,-1)],index[change(s,j,1)]) for j,x in enumerate(s) if not x
            and change(s,j,-1) in index]
        actions.append((forget,ask))
    def refutable(f):
        eligible=[c for c in f if len(c)<=w]
        won={i for i,s in enumerate(states) if any(
            all(s[abs(x)-1] == (-1 if x>0 else 1) for x in c) for c in eligible)}
        while True:
            new={i for i,(drop,query) in enumerate(actions) if i not in won and
                (any(j in won for j in drop) or any(a in won and b in won for a,b in query))}
            if not new: return index[(0,)*n] in won
            won.update(new)
    return refutable

def main():
    n=3
    clauses=[frozenset(x for x in s if x) for s in product(*[(0,-j,j) for j in range(1,n+1)]) if any(s)]
    games=[game_setup(n,w) for w in range(n+1)]
    count=refuted=full_n=small_n=strict=0
    for size in range(5):
        for f in combinations(clauses,size):
            for w,g in enumerate(games):
                by_game=g(f)
                full=oracle(f,w)
                reduced=compact(full)
                has_empty=frozenset() in full
                assert by_game==has_empty,(f,w,by_game,has_empty)
                assert (verify(f,w,reduced)[0]=='VERIFIED')==not_refutable(by_game)
                count+=1
                refuted+=by_game
                full_n+=len(full)
                small_n+=len(reduced)
                strict+=len(reduced)<len(full)
    assert count==71608 and refuted==4058
    print(f'PASS: {count} cases; partial-assignment game agrees; {refuted} refutable')
    print(f'PASS: closure sizes {full_n} vs {small_n}; strict reduction in {strict} cases')

def not_refutable(result): return not result

if __name__=='__main__': main()
