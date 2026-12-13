"""Small independent oracles plus boundary tests for the XilonXs adapters."""
from itertools import product,combinations
import json,os,random,unittest
from unified.engines import perform

def width_oracle(cnf,k):
    C={frozenset(c) for c in cnf if len(set(c))<=k and not (set(c)&{-x for x in c})}
    while True:
        if frozenset() in C:return True
        d=set()
        for a,b in combinations(C,2):
            for x in a:
                if -x not in b:continue
                c=(a-{x})|(b-{-x})
                if len(c)<=k and not any(-y in c for y in c):d.add(c)
        if d<=C:return False
        C.update(d)

def exec_(name,data):return perform(name,json.dumps(data).encode())
@unittest.skipUnless(os.environ.get("XILONXS_ROOT"),"connect XilonXs")
class XS(unittest.TestCase):
    def test_exact_width_and_no_sat_overclaim(self):
        cnf=[[1,2],[-1,2],[1,-2],[-1,-2]]
        z=exec_("resolution-width",dict(input=cnf,max_width=2))
        self.assertEqual(z["status"],"CERTIFIED")
        self.assertEqual(z["evidence"]["minimumWidth"],2)
        q=exec_("resolution-width",dict(input=cnf,max_width=1))
        self.assertEqual(q["status"],"CERTIFIED_LOWER_BOUND")
        self.assertNotEqual(q["status"],"SAT")

    def test_small_width_properties(self):
        rng=random.Random(22257)
        for _ in range(32):
            f=[[rng.choice((-1,1))*v for v in rng.sample(range(1,4),rng.randint(0,3))] for j in range(rng.randint(0,10))]
            z=exec_("resolution-width",dict(input=f,max_width=3))
            expected=next((k for k in range(4) if width_oracle(f,k)),None)
            self.assertEqual(z["evidence"]["minimumWidth"],expected)
            sat=any(all(any(bool(p[abs(l)-1])==(l>0) for l in c) for c in f) for p in product(range(2),repeat=3))
            if expected is not None:self.assertFalse(sat)
            else:self.assertEqual(z["status"],"CERTIFIED_LOWER_BOUND")

    def test_bigint_and_invalid_chain(self):
        vals=[str(2**j) for j in range(65)]+[str(2**64+1)]
        z=exec_("addition-chain",dict(chain=vals))
        self.assertEqual(z["status"],"CERTIFIED")
        self.assertEqual(z["evidence"]["metrics"]["small_steps"],1)
        self.assertEqual(z["evidence"]["metrics"]["weight"],2)
        self.assertEqual(exec_("addition-chain",dict(chain=["1","2","5"]))["status"],"REJECTED")
        with self.assertRaises(ValueError):exec_("addition-chain",dict(chain=[1,2,3]))
