import unittest,random
from arithmetic import score
from diophantine import solve,verify
class Extensions(unittest.TestCase):
 def test_sparse(self):
    r=random.Random(42)
    for _ in range(2000):
      t=[(r.randrange(80),r.randrange(-20,21)) for _ in range(10)]
      v=sum(c<<e for e,c in t); self.assertEqual(score(t)['sign'],(v>0)-(v<0))
      t=[(e,abs(c)) for e,c in t]; self.assertEqual(score(t)['weight'],sum(c<<e for e,c in t).bit_count())
 def test_huge(self):
    self.assertEqual(score([(0,1),(10**12,1)])['weight'],2)
    self.assertEqual(score([(0,1),(10**12,-1)])['sign'],-1)
 def test_equations(self):
    r=random.Random(43)
    for _ in range(1000):
      a=[r.randrange(-100,101) for _ in range(5)]; b=r.randrange(-1000,1001); self.assertTrue(verify(a,b,solve(a,b)))
 def test_invalid(self):
    self.assertFalse(verify([2],1,{'kind':'point','point':[1]}))
    self.assertFalse(verify([2],2,{'kind':'divisibility','gcd':2}))
