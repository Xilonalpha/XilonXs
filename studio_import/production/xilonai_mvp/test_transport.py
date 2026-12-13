import unittest,random,itertools,json
import transport
from unified.engines import perform
class TransportTest(unittest.TestCase):
 def test_random(self):
    rng=random.Random(200)
    for _ in range(500):
        s=[rng.randrange(4) for i in range(2)];d=[rng.randrange(4) for i in range(2)];c=[[rng.choice([None,0,1,3,7]) for j in range(2)] for i in range(2)];p=dict(supply=s,demand=d,cost=c)
        vals=[sum(x*(v or 0) for x,v in zip(f,sum(c,[]))) for f in itertools.product(range(4),repeat=4) if f[0]+f[1]<=s[0] and f[2]+f[3]<=s[1] and f[0]+f[2]==d[0] and f[1]+f[3]==d[1] and all(v is not None or x==0 for x,v in zip(f,sum(c,[])))]
        r=transport.solve(p);self.assertTrue(transport.verify(p,r));self.assertEqual(r.get('cost_cents'),min(vals) if vals else None)
 def test_tamper(self):
    p=dict(supply=[2],demand=[1],cost=[[4]]);r=transport.solve(p);r['cost_cents']=3;self.assertFalse(transport.verify(p,r))
 def test_studio(self):
    for mode,status in [('transport','OPTIMAL'),('transport-replay','CERTIFIED')]:
        with open('examples/'+mode+'.json','rb') as f:self.assertEqual(perform(mode,f.read())['status'],status)
