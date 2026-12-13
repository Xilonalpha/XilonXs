import unittest,random,itertools,json
import allocation
from unified.engines import perform
class AllocationTest(unittest.TestCase):
 def test_differential(self):
    rng=random.Random(193)
    for _ in range(500):
      rs=[dict(name=str(i),capacity=rng.randrange(5),unit_cost_cents=rng.randrange(10)) for i in range(rng.randrange(1,5))];d=rng.randrange(12);p=dict(demand=d,resources=rs)
      vals=[sum(x*r['unit_cost_cents'] for x,r in zip(xs,rs)) for xs in itertools.product(*(range(r['capacity']+1) for r in rs)) if sum(xs)==d]
      r=allocation.solve(p);self.assertTrue(allocation.verify(p,r));self.assertEqual(r.get('cost_cents'),min(vals) if vals else None)
 def test_tamper(self):
    p=dict(demand=1,resources=[dict(name='a',capacity=2,unit_cost_cents=3)]);r=allocation.solve(p);r['cost_cents']=2;self.assertFalse(allocation.verify(p,r))
 def test_studio(self):
    with open('examples/allocation.json','rb') as f: r=perform('allocation',f.read())
    self.assertEqual(r['evidence']['cost_cents'],2400)
    with open('examples/allocation-replay.json','rb') as f:self.assertEqual(perform('allocation-replay',f.read())['status'],'CERTIFIED')
