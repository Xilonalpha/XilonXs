from contextlib import closing
from pathlib import Path
import json,tempfile,os,unittest,sqlite3
from unittest.mock import patch
from unified.engines import perform
def go(mode,p):return perform(mode,json.dumps(p).encode())
class UnifiedCertified(unittest.TestCase):
    def test_explicit_cuts_and_tamper(self):
        p={"matrix":[[2],[-2]],"rhs":[1,-1],"dimension":1}
        z=go("exact-job",dict(operation="exact-certificate",problem=p))
        self.assertEqual(z["status"],"CERTIFIED")
        c=z["evidence"]["result"]["certificate"]
        self.assertEqual(go("graph-job",dict(operation="verify-exact-certificate",problem=p,certificate=c))["status"],"CERTIFIED")
        self.assertEqual(go("graph-job",dict(operation="verify-exact-certificate",problem=p,certificate=c[:-1]))["status"],"REJECTED")

    def test_count_is_not_allagan_completion_count(self):
        r=perform("combinatorics-job",Path("examples/combinatorics-job.json").read_bytes())
        self.assertIn("not full Allagan",r["scope"])
        self.assertEqual(r["category"],"INDEPENDENT_RESEARCH")
        self.assertEqual(r["evidence"]["independent_small_check"],506)

    def test_structural_and_orchestrator(self):
        r=perform("structural-job",Path("examples/structural-job.json").read_bytes())
        self.assertFalse(r["evidence"]["result"]["equivalent"])
        self.assertTrue(r["evidence"]["independent_small_orbit_check"])
        r=perform("orchestrate-job",Path("examples/orchestrate-job.json").read_bytes())
        self.assertEqual(r["status"],"CERTIFIED")
        self.assertEqual(r["evidence"]["method"],"explicit_integer_rows")
        r=go("orchestrate-job",dict(operation="orchestrate",problem={"dimension":1,"rows":[[1,10]],"box":[[1,4]]},budget=1))
        self.assertEqual(r["status"],"UNRESOLVED")
        p=r["evidence"]["resume_input"];p["budget"]=128
        self.assertEqual(go("orchestrate-job",p)["status"],"WITNESS")

    def test_saved_enhanced_job(self):
        req=Path("examples/exact-job.json").read_bytes()
        with tempfile.TemporaryDirectory() as d:
            db=Path(d)/"local.sqlite"
            with patch.dict(os.environ,XILON_JOBS_DB=str(db)):
                r=perform("save-job",req)
            with closing(sqlite3.connect(db)) as f:
                k,p=f.execute("select id,result from jobs").fetchone()
            self.assertEqual(k,r["evidence"]["job_id"])
            self.assertEqual(json.loads(p)["status"],"CERTIFIED")
