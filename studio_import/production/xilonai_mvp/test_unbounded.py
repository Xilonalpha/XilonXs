import unittest
from unbounded import solve,verify
class TestUnbounded(unittest.TestCase):
    def test_conflict(self):
        A=[[1,-1],[0,1],[-1,0]]; b=[-1,0,0]; r=solve(A,b,2); self.assertEqual(r['status'],'CERTIFIED_INFEASIBLE'); self.assertTrue(verify(A,b,2,r))
    def test_integer(self):
        self.assertEqual(solve([[2],[-2]],[1,-1],1)['status'],'CERTIFIED_INFEASIBLE')
    def test_unknown(self):
        self.assertEqual(solve([[-1]],[-2],1)['status'],'UNRESOLVED')
    def test_witness(self):
        self.assertTrue(verify([[1]],[1],1,solve([[1]],[1],1)))
    def test_tamper(self):
        self.assertFalse(verify([[1]],[1],1,{'status':'CERTIFIED_INFEASIBLE','trace':[]}))
