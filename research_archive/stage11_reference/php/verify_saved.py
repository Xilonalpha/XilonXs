from itertools import product
from json import load
from family_bench import php,check_trace
from lab import verify
from strategy_test import game_setup

def sat_truth(f,n):
    return any(all(any(bits[abs(x)-1] == (x>0) for x in c) for c in f) for bits in product((False,True),repeat=n))

with open('php-results.json',encoding='utf-8') as f:
    data=load(f)
assert {(v['pigeons'],v['holes']) for v in data}=={(2,1),(3,2),(4,3)}
for case in data:
    m,n=case['pigeons'],case['holes']; w=case['width']; F=php(m,n)
    low={frozenset(c) for c in case['lower']}
    assert verify(F,w-1,low)[0]=='VERIFIED'
    assert check_trace(F,w,case['upper'])
    assert not game_setup(m*n,w-1)(F) and game_setup(m*n,w)(F)
    assert not sat_truth(F,m*n)
    ctrl=php(n,n)
    diag={i*n+i+1 for i in range(n)}
    assert all(any((x>0)==(abs(x) in diag) for x in c) for c in ctrl)
    assert not game_setup(n*n,w)(ctrl)
    print(f'PASS PHP({m},{n}): exact width {w}, certificates and game agree, diagonal SAT control')
