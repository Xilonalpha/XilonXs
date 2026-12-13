import os
import unittest
from unittest.mock import patch
from unified import rewind
from unified.engines import Missing
from unified.xs_budget_pilot import check_rows,fixture,invoke,jobs,pilot,predict,problem,required

class XilonBudgetPilot(unittest.TestCase):
    def test_exact_model_is_bound(self):
        p=problem()
        cert,view=rewind.solve(p)
        self.assertEqual((view["effects"],view["minimum_tests"]),(3,1))
        v=view["cases"][0]["values"]
        self.assertEqual(v["buget_perechi"]-v["origine"],1)
        p["after_csv"]=p["after_csv"].replace(",-1\n",",0\n",1)
        with self.assertRaises(ValueError):
            rewind.verify(p,cert)

    def test_fixture_orientation_and_boundary(self):
        self.assertEqual(fixture(8)[-1],[-1])
        self.assertEqual(fixture(8,True)[:2],[[1],[-1]])
        self.assertEqual(required(128),8129)
        self.assertEqual(predict("n128",8128,128,"before"),("UNKNOWN",8129))
        self.assertEqual(predict("n128",8129,128,"before"),("REFUTED",8129))

    def test_incomplete_execution_not_verified(self):
        with self.assertRaisesRegex(ValueError,"incomplete"):
            check_rows(jobs(),[])
        with self.assertRaises(ValueError):
            invoke(b'{}')
        with patch.dict(os.environ,{"XILONXS_ROOT":"/nonexistent/checkout"}):
            with self.assertRaises(Missing):
                pilot()

    @unittest.skipUnless(os.environ.get("XILONXS_ROOT"),"XilonXs checkout not configured")
    def test_both_pinned_commits(self):
        doc=invoke(b"")
        self.assertEqual(doc["status"],"VERIFIED_PILOT")
        e=doc["evidence"]
        self.assertEqual(e["runtime_runs"],28)
        cap=[r for r in e["observed"] if r["budget"]==1 and r["fixture"]!="control"]
        self.assertEqual(len(cap),3)
        self.assertTrue(all(r["before"]["status"]=="UNKNOWN" and r["after"]["trace_check"] is True for r in cap))

if __name__=="__main__":
    unittest.main()
