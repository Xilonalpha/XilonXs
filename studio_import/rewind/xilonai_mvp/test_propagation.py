import unittest,random,itertools
from propagation import solve,replay
class PropagationTests(unittest.TestCase):
 def test_random(self):
  rng=random.Random(42)
  for _ in range(1000):
   n=rng.randint(1,3);p={'dimension':n,'box':[[-3,3]]*n,'rows':[[rng.randint(-5,5) for _ in range(n+1)] for _ in range(5)]}
   valid=[x for x in itertools.product(range(-3,4),repeat=n) if all(sum(a*b for a,b in zip(r,x))<=r[-1] for r in p['rows'])]
   s=solve(p)
   if valid:self.assertEqual(s['status'],'WITNESS');self.assertIn(tuple(s['point']),valid)
   else:self.assertEqual(replay(p,s['certificate'])['status'],'CERTIFIED')
 def test_large(self):
  p={'dimension':1,'box':[[-10**100,10**100]],'rows':[[2,1],[-2,-1]]};s=solve(p);self.assertEqual(s['nodes'],2);replay(p,s['certificate'])
 def test_tamper(self):
  p={'dimension':1,'box':[[0,10]],'rows':[[2,1],[-2,-1]]};s=solve(p);s['certificate']['tree'][1]=-1
  with self.assertRaises(ValueError):replay(p,s['certificate'])
