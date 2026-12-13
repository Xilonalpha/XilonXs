import copy,json,os,random,unittest
from pathlib import Path
from unittest.mock import patch
from unified.engines import perform
from unified.extensions import sparse_direct
from arithmetic import score

class NewModules(unittest.TestCase):
    def test_sparse_signed_and_gap(self):
        r=random.Random(92034)
        for _ in range(500):
            z=[(r.randrange(-64,128),r.randrange(-30,31)) for _ in range(r.randrange(1,9))]
            m=min(e for e,c in z);v=sum(c<<(e-m) for e,c in z)
            a=sparse_direct(z)
            self.assertEqual(a["sign"],(v>0)-(v<0))
            self.assertEqual(score(z),a)
        cert=perform("sparse",Path('examples/sparse.json').read_bytes())
        self.assertEqual(cert["evidence"]["result"],{"sign":1,"weight":3})

    def test_bezout_and_standalone_affine_conflict(self):
        r=perform("diophantine",b'{"coefficients":[6,10],"rhs":7}')
        self.assertEqual(r["evidence"]["claim"],"infeasible")
        z=b'{"matrix":[[1,1],[1,-1]],"rhs":[0,1],"dimension":2}'
        with patch.dict(os.environ,{"XILONAIMATE_ROOT":""}):
            a=perform("affine",z)
            self.assertEqual(a["status"],"REPLAYED")
            self.assertEqual(a["evidence"]["certificate"]["kind"],"contradiction")

    @unittest.skipUnless(os.environ.get("XILONAIMATE_ROOT"),"connect source checkout")
    def test_affine_feasibility_crosscheck(self):
        a=perform("affine",Path("examples/affine.json").read_bytes())
        self.assertEqual(a["evidence"]["independent_feasibility_check"]["claim"],"feasible")
        z=b'{"matrix":[[1,1],[1,-1]],"rhs":[0,1],"dimension":2}'
        a=perform("affine",z)
        self.assertEqual(a["status"],"CERTIFIED")
        self.assertEqual(a["evidence"]["independent_feasibility_check"]["claim"],"infeasible")

    @unittest.skipUnless(os.environ.get("XILONAIMATE_ROOT"),"connect source checkout")
    def test_real_checkpoint_and_tamper(self):
        s=Path("examples/shifts.json").read_bytes()
        first=perform("shifts-start",s)
        self.assertEqual(first["status"],"UNRESOLVED")
        self.assertEqual(len(first["evidence"]["open"]),13)
        raw=first["evidence"]["resume_input"]
        z=perform("shifts-resume",json.dumps(raw).encode())
        a=perform("shifts",s)
        self.assertEqual(z["status"],"CERTIFIED")
        self.assertEqual(z["evidence"]["certificate"],a["evidence"]["certificate"])
        self.assertEqual(z["evidence"]["result"]["weights"],[2,3,4,5,6])
        self.assertEqual(z["evidence"]["verified_shards"],2)
        for change in (lambda r:r["problem"]["terms"].append([1,[0,0,0,0]]),
                       lambda r:r["frontier"]["tree"].pop()):
            bad=copy.deepcopy(raw);change(bad)
            with self.assertRaises(ValueError):perform("shifts-resume",json.dumps(bad).encode())
