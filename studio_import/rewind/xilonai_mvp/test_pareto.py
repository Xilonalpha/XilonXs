import unittest,random,pareto,copy,tempfile,batch
class TestPareto(unittest.TestCase):
 def test_random(self):
    rng=random.Random(18)
    for _ in range(40):
        p={'dimension':2,'box':[[0,3],[0,3]],'rows':[[-1,-1,-rng.randrange(7)]]};o=[[rng.randrange(-2,3) for _ in range(2)] for _ in range(2)]
        vs={tuple(sum(a*b for a,b in zip(c,[x,y])) for c in o) for x in range(4) for y in range(4) if -x-y<=p['rows'][0][-1]}
        expected=sorted(v for v in vs if not any(w!=v and all(a<=b for a,b in zip(w,v)) for w in vs))
        r=pareto.solve(p,o,100000);self.assertEqual(pareto.frontier(r),[list(v) for v in expected])
 def test_tamper(self):
    p={'dimension':1,'box':[[0,2]],'rows':[[1,2]]};o=[[1],[-1]];r=pareto.solve(p,o);r['leaves'].pop()
    with self.assertRaises((ValueError,KeyError)):pareto.verify(p,o,r)
 def test_budget(self):
    p={'dimension':1,'box':[[0,2]],'rows':[[1,2]]};self.assertEqual(pareto.solve(p,[[1],[-1]],1)['status'],'UNRESOLVED')
 def test_batch(self):
    with tempfile.TemporaryDirectory() as d:
        p={'dimension':1,'box':[[0,2]],'rows':[[1,2]]};r=batch.run([{'operation':'adaptive','problem':p}]*2,d+'/db');self.assertEqual(len(r),2)
