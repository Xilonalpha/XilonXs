import unittest,random,itertools,structural,orchestrator,service
class Structural(unittest.TestCase):
    def test_cycles(self):
        self.assertFalse(structural.compare({'left':[1,2,3,4,5,0],'right':[1,0,3,4,5,2]})['equivalent'])
    def test_permutations(self):
        r=random.Random(153)
        for _ in range(500):
            n=r.randrange(1,40);f=[r.randrange(n) for _ in range(n)];p=list(range(n));r.shuffle(p);g=[0]*n
            for i in range(n):g[p[i]]=p[f[i]]
            self.assertEqual(structural.canonical(f),structural.canonical(g))
    def test_exhaustive(self):
        n=4; seen={}; perms=list(itertools.permutations(range(n)))
        for f in itertools.product(range(n),repeat=n):
            variants=[]
            for p in perms:
                g=[0]*n
                for i in range(n):g[p[i]]=p[f[i]]
                variants.append(tuple(g))
            key=tuple(tuple(c) for c in structural.canonical(list(f))); target=min(variants)
            self.assertEqual(seen.setdefault(key,target),target)
        self.assertEqual(len(seen),len(set(seen.values())))
    def test_invalid(self):
        with self.assertRaises(ValueError):structural.canonical([True])
    def test_orchestrator(self):
        p={'dimension':1,'rows':[[2,1],[-2,-1]],'box':[[0,10]]}
        self.assertEqual(orchestrator.solve(p)['status'],'CERTIFIED_INFEASIBLE')
    def test_pipeline_random(self):
        r=random.Random(9)
        for _ in range(300):
            p={'dimension':2,'rows':[[r.randrange(-3,4),r.randrange(-3,4),r.randrange(-5,6)] for i in range(4)],'box':[[-2,2],[-2,2]]}
            feasible=any(all(a*x+b*y<=c for a,b,c in p['rows']) for x,y in itertools.product(range(-2,3),repeat=2))
            out=orchestrator.solve(p);self.assertEqual(out['status']=='WITNESS',feasible);self.assertNotEqual(out['status'],'UNRESOLVED')
    def test_api(self):
        self.assertTrue(service.dispatch({'operation':'structural','problem':{'left':[0],'right':[0]}})['equivalent'])
