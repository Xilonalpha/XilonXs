import unittest,random,itertools,exact_certificate as e,service
class ExactTests(unittest.TestCase):
 def test_floor(self):
  A=[[2],[-2]];b=[1,-1];r=e.solve(A,b,1);self.assertEqual(r['status'],'CERTIFIED_INFEASIBLE');self.assertTrue(e.verify(A,b,1,r['certificate']))
 def test_tamper(self):
  self.assertFalse(e.verify([[1],[-1]],[0,0],1,[['add',0,1,1,1]]));self.assertFalse(e.verify([[1]], [0],1,[['floor',-1]]))
 def test_random(self):
  rng=random.Random(42)
  for _ in range(500):
   A=[[1,0],[-1,0],[0,1],[0,-1]]+[[rng.randint(-4,4) for _ in range(2)] for j in range(5)];b=[3]*4+[rng.randint(-8,8) for j in range(5)]
   r=e.solve(A,b,2)
   if r['status']=='CERTIFIED_INFEASIBLE':
    self.assertTrue(e.verify(A,b,2,r['certificate']));self.assertFalse(any(all(sum(x*y for x,y in zip(a,p))<=v for a,v in zip(A,b)) for p in itertools.product(range(-3,4),repeat=2)))
 def test_api(self):
  self.assertEqual(service.dispatch({'operation':'exact-certificate','problem':{'matrix':[[2],[-2]],'rhs':[1,-1],'dimension':1}})['status'],'CERTIFIED_INFEASIBLE')
