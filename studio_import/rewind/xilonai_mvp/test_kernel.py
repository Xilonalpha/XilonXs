import unittest
from kernel import verify,search
class KernelTests(unittest.TestCase):
    def test_contradiction(self):
        p={'dimension':1,'rows':[[1,2],[-1,-3]]}; self.assertEqual(verify(p,search(p))['status'],'CERTIFIED')
    def test_unknown(self):
        self.assertIsNone(search({'dimension':1,'rows':[[1,2],[-1,0]]}))
    def test_bad_certificate(self):
        with self.assertRaises(ValueError): verify({'dimension':1,'rows':[[1,2]]},{'kind':'nonnegative_combination','weights':[1]})
    def test_negative(self):
        with self.assertRaises(ValueError): verify({'dimension':1,'rows':[[1,2]]},{'kind':'nonnegative_combination','weights':[-1]})
    def test_unknown_tag(self):
        with self.assertRaises(ValueError): verify({'dimension':1,'rows':[[0,-1]]},{'kind':'fake','weights':[1]})
    def test_zero_row(self):
        p={'dimension':2,'rows':[[0,0,-1]]}; self.assertEqual(verify(p,search(p))['contradiction_rhs'],-1)
    def test_dimension(self):
        with self.assertRaises(ValueError): search({'dimension':2,'rows':[[1,2]]})
    def test_bool(self):
        with self.assertRaises(ValueError): search({'dimension':1,'rows':[[True,2]]})
if __name__=='__main__': unittest.main()
