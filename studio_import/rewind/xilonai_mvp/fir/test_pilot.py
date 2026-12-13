import copy
import itertools
import json
from pathlib import Path
import random
import unittest
from global_design import optimize
from verify_global import check

class Pilot(unittest.TestCase):
    def test_exhaustive_small_independent(self):
        D=32; T=8
        rng=random.Random(92113)
        for _ in range(75):
            a,b=(rng.randrange(-5,21) for i in range(2))
            H=[a,b,D-2*(a+b),b,a]
            k,t=optimize(H,D//T,T)
            def loss(k):return sum(abs(x*4-h) for x,h in zip(k,H))
            candidates=([x,y,T-2*(x+y),y,x] for x,y in itertools.product(range(-10,11),repeat=2))
            self.assertEqual(loss(k),min(map(loss,candidates)))

    def test_bad_evidence(self):
        raw=Path("reference.json").read_bytes()
        cert=json.loads(Path("global-certificate.json").read_bytes())
        for field in ("slope","errors","acc_bits","coefficients","witness"):
            bad=copy.deepcopy(cert)
            r=bad["entries"][0]["candidates"][0]
            if isinstance(r[field],list):r[field][0]+=int(1e9)
            else:r[field]+=int(1e9)
            with self.assertRaises((ValueError,TypeError)):
                check(raw,bad)
        with self.assertRaises(ValueError):
            check(raw+b"\n",cert)
        bad=copy.deepcopy(cert);bad["entries"][0]["candidates"].pop(0)
        with self.assertRaises(ValueError):
            check(raw,bad)

if __name__=="__main__":
    unittest.main()
