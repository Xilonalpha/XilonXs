import unittest,random,itertools,json
import production,service
from unified.engines import perform
class ProductionTest(unittest.TestCase):
 def test_random(self):
    rng=random.Random(301)
    for _ in range(500):
        n=rng.randrange(1,5);p=dict(capacity=[rng.randrange(4) for _ in range(n)],unit_cost=[rng.randrange(8) for _ in range(n)],demand=[rng.randrange(4) for _ in range(n)],holding_cost=[rng.randrange(4) for _ in range(n-1)])
        vals=[]
        for x in itertools.product(*(range(v+1) for v in p['capacity'])):
            stock=[sum(x[:i+1])-sum(p['demand'][:i+1]) for i in range(n)]
            if min(stock)>=0 and stock[-1]==0:vals.append(sum(a*b for a,b in zip(x,p['unit_cost']))+sum(a*b for a,b in zip(stock,p['holding_cost'])))
        r=production.solve(p);self.assertTrue(production.verify(p,r));self.assertEqual(r.get('cost_cents'),min(vals) if vals else None)
 def test_tamper(self):
    p=dict(capacity=[2,0],unit_cost=[1,2],demand=[0,2],holding_cost=[3]);r=production.solve(p);r['inventory'][0]=0;self.assertFalse(production.verify(p,r))
 def test_studio(self):
    for mode,status in [('production','OPTIMAL'),('production-replay','CERTIFIED')]:
        with open('examples/'+mode+'.json','rb') as f:self.assertEqual(perform(mode,f.read())['status'],status)
    with open('examples/production.json') as f:p=json.load(f)
    self.assertTrue(production.verify(p,service.dispatch({'operation':'production','problem':p})))
