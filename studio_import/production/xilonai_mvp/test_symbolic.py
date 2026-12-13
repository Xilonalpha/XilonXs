import unittest,random
from symbolic import canonical,multiply,evaluate
from symmetry import orbit,permute,verify
class Symbolic(unittest.TestCase):
    def test_cancel(self): self.assertEqual(canonical([[[2],3],[[2],-3]],1),[])
    def test_product(self):
        r=random.Random(42)
        for _ in range(500):
            a,b=[[[[r.randrange(4) for _ in range(3)],r.randrange(-5,6)] for _ in range(5)] for _ in range(2)]
            x=[r.randrange(-3,4) for _ in range(3)]
            self.assertEqual(evaluate(multiply(a,b,3),x),evaluate(a,x)*evaluate(b,x))
    def test_orbit(self):
        r=random.Random(43)
        for _ in range(100):
            a=[[[r.randrange(3) for _ in range(4)],r.randrange(-2,3)] for _ in range(5)]
            p=r.sample(range(4),4); o=orbit(a,4)
            self.assertEqual(o['canonical'],orbit(permute(a,p),4)['canonical']); self.assertTrue(verify(a,4,o))
    def test_stabilizer(self): self.assertEqual(orbit([[[1,1,1],1]],3)['orbit_size'],1)
    def test_tamper(self):
        a=[[[1,0],1]]; o=orbit(a,2); o['orbit_size']=99; self.assertFalse(verify(a,2,o))
    def test_budget(self): self.assertEqual(orbit([],8)['status'],'UNRESOLVED')
    def test_invalid(self):
        with self.assertRaises(ValueError): canonical([[[True],1]],1)
