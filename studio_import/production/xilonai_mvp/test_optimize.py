import unittest,random,itertools,copy,optimize,service
class TestOptimize(unittest.TestCase):
 def test_differential(self):
    rng=random.Random(23)
    for _ in range(250):
        p={'dimension':2,'box':[[-2,2],[-2,2]],'rows':[[rng.randint(-3,3),rng.randint(-3,3),rng.randint(-4,4)] for j in range(3)]}
        obj=[[rng.randint(-3,3),rng.randint(-3,3)] for j in range(2)]
        pts=[x for x in itertools.product(range(-2,3),repeat=2) if all(optimize.value(a[:-1],x)<=a[-1] for a in p['rows'])]
        r=optimize.solve(p,obj)
        if pts:self.assertEqual(r['values'],list(min(tuple(optimize.value(a,x) for a in obj) for x in pts)));self.assertTrue(optimize.verify(p,obj,r))
        else:self.assertEqual(r['status'],'CERTIFIED')
 def test_tamper(self):
    p={'dimension':1,'box':[[0,5]],'rows':[[-1,-2]]};r=optimize.solve(p,[[1]]);r['values']=[1]
    with self.assertRaises(ValueError):optimize.verify(p,[[1]],r)
 def test_budget(self):
    p={'dimension':1,'box':[[0,100]],'rows':[[1,100]]};self.assertEqual(optimize.solve(p,[[1]],1)['status'],'UNRESOLVED')
 def test_api(self):
    p={'constraints':{'dimension':1,'box':[[0,5]],'rows':[[-1,-2]]},'objectives':[[1]]};r=service.dispatch({'operation':'optimize','problem':p});self.assertTrue(service.dispatch({'operation':'verify-optimize','problem':p,'certificate':r})['verified'])
