"""Test de transfer: importă algoritmii originali, fără a-i copia."""
import importlib.util
import random
import sys
import time
from pathlib import Path
root = Path(sys.argv[1])
def load(name, path):
    spec = importlib.util.spec_from_file_location(name, root / path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
s = load("separation", "xilon_fraction_state/separation.py")
l = load("linear", "xilon_proof_engine/linear.py")
rng = random.Random(2101)
for _ in range(10_000):
    exps = [rng.randrange(0, 2048) for i in range(rng.randrange(1, 25))]
    c = [rng.randrange(-64, 65) for _ in exps]
    for coeff in (c, list(map(abs, c))):
        x = sum(k << e for k, e in zip(coeff, exps))
        sign, weight = s.score_case(*s.representation(exps, coeff))
        if sign != (x > 0) - (x < 0):
            raise AssertionError("semn incorect")
        if min(coeff) >= 0 and weight != x.bit_count():
            raise AssertionError("pondere incorectă")
print("20.000 comparații: semn și, pentru sume pozitive, pondere, concordante cu aritmetica directă.")
B = 10**12
t = time.perf_counter()
huge = s.score_case(*s.representation([0,B,B+1,B+2], [1,6,1,1]))
hidden = s.score_case(*s.representation([0,B,B+1], [-1,2,-1]))
if huge != (1, 3) or hidden != (-1,None):
    raise AssertionError((huge, hidden))
print(f"Decalaj de 10^12: 1 + 12·2^B are 3 biți unu; 2·2^B − 2^(B+1) − 1 are semnul −; ambele în {time.perf_counter()-t:.6g} s.")
C = 10**80
bad = [((2,),2*C+1),((-2,),-(2*C+1))]
good = [((2,),2*C+2),((-2,),-(2*C+2))]
for rows,witness in ((bad,None),(good,[C+1])):
    proof=l.solve(rows,1)
    if l.replay(rows,1,proof)!=witness:
        raise AssertionError("certificat nevalid")
print("Modulul întreg face diferența între 2x=2·10^80+1 (imposibil) și 2x=2·10^80+2 (martor întreg).")
