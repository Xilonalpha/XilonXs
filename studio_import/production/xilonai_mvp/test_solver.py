import unittest,random,itertools,copy
from solver import solve,replay
class SolverTests(unittest.TestCase):
 def test_random(self):
  rng=random.Random(23)
  for _ in range(300):
   p={'dimension':2,'box':[[-2,2],[-2,2]],'rows':[[rng.randint(-3,3) for _ in range(3)] for _ in range(4)]}
   valid=[x for x in itertools.product(range(-2,3),repeat=2) if all(sum(a*b for a,b in zip(r,x))<=r[-1] for r in p['rows'])]
   s=solve(p)
   if valid: self.assertEqual(s['status'],'WITNESS');self.assertIn(tuple(s['point']),valid)
   else: self.assertEqual(replay(p,s['certificate'])['status'],'CERTIFIED')
 def test_integer_only(self):
  p={'dimension':1,'box':[[0,1]],'rows':[[2,1],[-2,-1]]}; s=solve(p);self.assertEqual(replay(p,s['certificate'])['nodes'],3)
 def test_budget(self):
  self.assertEqual(solve({'dimension':1,'box':[[0,1]],'rows':[[2,1],[-2,-1]]},1)['status'],'UNRESOLVED')
 def test_tamper(self):
  p={'dimension':1,'box':[[0,1]],'rows':[[2,1],[-2,-1]]}; c=solve(p)['certificate'];c['tree'][4]=['row',1]
  with self.assertRaises(ValueError):replay(p,c)
 def test_hash(self):
  p={'dimension':1,'box':[[0,1]],'rows':[[2,1],[-2,-1]]}; c=solve(p)['certificate'];p['box']=[[0,2]]
  with self.assertRaises(ValueError):replay(p,c)
