import unittest
import combinatorics as c
import allagan_orbits as a
class TestCombinatorics(unittest.TestCase):
    def test_parallel(self):
        for n in range(2,7):
            p={'kind':'parallel','dimension':n}; r=c.count(p)
            self.assertEqual(r['count'],a.parallel_bruteforce(n)); self.assertTrue(c.verify(p,r))
    def test_wreath(self):
        for n in range(1,6):
            for q in range(2,5):
                self.assertEqual(c.count({'kind':'wreath-types','dimension':n,'alphabet':q})['count'],a.conjugacy_type_count(n,q))
    def test_506(self):
        self.assertEqual(c.count({'kind':'wreath-types','dimension':5,'alphabet':4})['count'],506)
    def test_tamper(self):
        p={'kind':'parallel','dimension':6}; r=c.count(p); r['count']+=1; self.assertFalse(c.verify(p,r))
    def test_api(self):
        import service
        self.assertEqual(service.dispatch({'operation':'combinatorics','problem':{'kind':'wreath-types','dimension':5,'alphabet':4}})['count'],506)
