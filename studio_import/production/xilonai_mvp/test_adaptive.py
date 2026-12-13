import unittest,random,itertools,adaptive,service,copy
class TestAdaptive(unittest.TestCase):
 def test_random(self):
    rng=random.Random(44)
    for _ in range(300):
        p={'dimension':2,'box':[[-2,2],[-2,2]],'rows':[[rng.randint(-3,3) for _ in range(3)] for j in range(4)]}
        feasible=any(adaptive.witness(p,list(x)) for x in itertools.product(range(-2,3),repeat=2))
        r=adaptive.solve(p,1000)
        self.assertEqual(r['status'],'WITNESS' if feasible else 'CERTIFIED_INFEASIBLE');self.assertTrue(adaptive.verify(p,r))
 def test_cuts(self):
    p={'dimension':1,'box':[[0,10]],'rows':[[2,1],[-2,-1]]};r=adaptive.solve(p);self.assertEqual(r['method'],'cuts');self.assertTrue(adaptive.verify(p,r))
 def test_resume(self):
    p={'dimension':1,'box':[[0,10]],'rows':[[1,5],[-1,-5]]};r=adaptive.solve(p,1)
    for _ in range(30):
        if r['status']!='UNRESOLVED':break
        r=adaptive.solve(p,1,r['checkpoint'])
    self.assertEqual(r['point'],[5]);self.assertTrue(adaptive.verify(p,r))
 def test_tamper(self):
    p={'dimension':1,'box':[[0,10]],'rows':[[1,5]]};r=adaptive.solve(p);r['point']=[6];self.assertFalse(adaptive.verify(p,r))
 def test_api(self):
    p={'dimension':1,'box':[[0,10]],'rows':[[1,5]]};r=service.dispatch({'operation':'adaptive','problem':p});self.assertTrue(service.dispatch({'operation':'verify-adaptive','problem':p,'certificate':r})['verified'])
