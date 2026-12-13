import unittest,random
from carry import normalize,verify
class CarryTests(unittest.TestCase):
    def test_random(self):
        r=random.Random(23)
        for _ in range(1000):
            t=[[r.randrange(80),r.randrange(1000)] for _ in range(15)]
            v=sum(c<<e for e,c in t); q=normalize(t)
            self.assertEqual(q['positions'],[i for i in range(v.bit_length()) if v>>i&1]); self.assertTrue(verify(t,q))
    def test_sparse(self):
        t=[[0,3],[10**12,7],[10**12,1]]; q=normalize(t)
        self.assertEqual(q['positions'],[0,1,10**12+3]); self.assertTrue(verify(t,q))
    def test_tamper(self):
        self.assertFalse(verify([[0,3]],{'positions':[0,2],'weight':2}))
    def test_invalid(self):
        with self.assertRaises(ValueError): normalize([[0,-1]])
