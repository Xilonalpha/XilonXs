import unittest,random,signed_binary as s,service
class SignedBinary(unittest.TestCase):
 def test_random(self):
    rng=random.Random(42)
    for _ in range(5000):
        t=[[rng.randrange(-20,50),rng.randrange(-1000,1001)] for _ in range(rng.randrange(20))]
        v=sum(c<<(e+20) for e,c in t);r=s.runs(t)
        self.assertEqual(r['sign'],(v>0)-(v<0));self.assertEqual(r['weight'],abs(v).bit_count())
        self.assertEqual(sum(((1<<(b-a+1))-1)<<(a+20) for a,b in r['runs']),abs(v));self.assertTrue(s.verify(t,r))
 def test_gap(self):
    t=[[10**12,1],[0,-1]];r=s.runs(t);self.assertEqual(r['runs'],[[0,10**12-1]]);self.assertTrue(s.verify(t,r));r['weight']-=1;self.assertFalse(s.verify(t,r))
 def test_api(self):
    self.assertEqual(service.dispatch({'operation':'signed-binary','problem':{'terms':[[0,-7]]}})['sign'],-1)
