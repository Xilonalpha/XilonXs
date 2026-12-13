import unittest,random
from affine import reduce_system,verify
class Affine(unittest.TestCase):
 def test_unbounded(self):
    A=[[2,3,0],[0,2,5]]; b=[10**100,7]; p=reduce_system(A,b,3); self.assertEqual(p['kind'],'point'); self.assertTrue(verify(A,b,3,p)); self.assertEqual(len(p['basis']),1)
 def test_conflict(self):
    A=[[1,1],[1,-1]]; b=[0,1]; p=reduce_system(A,b,2); self.assertEqual(p['kind'],'contradiction'); self.assertTrue(verify(A,b,2,p)); p['rhs']=0; self.assertFalse(verify(A,b,2,p))
 def test_random(self):
    rng=random.Random(42)
    for _ in range(1000):
      n=rng.randrange(1,6); A=[[rng.randrange(-9,10) for _ in range(n)] for _ in range(rng.randrange(1,7))]; x=[rng.randrange(-20,21) for _ in range(n)]; b=[sum(u*v for u,v in zip(a,x)) for a in A]; p=reduce_system(A,b,n); self.assertEqual(p['kind'],'point'); self.assertTrue(verify(A,b,n,p))
