from contextlib import closing
import os,json,sqlite3,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
from unified.engines import perform
def go(mode,p):
    return perform(mode,json.dumps(p).encode())
class Integration(unittest.TestCase):
    def test_graph_job_and_sqlite(self):
        z=json.loads(Path("examples/graph-job.json").read_bytes())
        with tempfile.TemporaryDirectory() as d:
            db=Path(d)/"jobs.sqlite"
            with patch.dict(os.environ,XILON_JOBS_DB=str(db)):
                a=go("graph-job",z);self.assertFalse(db.exists())
                b=go("save-job",z);c=go("save-job",z)
            self.assertEqual(a["evidence"]["result"]["distance"],[0,3,2,7])
            self.assertEqual(b["evidence"]["job_id"],c["evidence"]["job_id"])
            with closing(sqlite3.connect(db)) as f:self.assertEqual(f.execute("SELECT COUNT(*) FROM jobs").fetchone()[0],1)
            p=a["evidence"]["result"];p["distance"][1]+=1
            with self.assertRaises(ValueError):go("graph-job",dict(operation="verify-graph",problem=z["problem"],certificate=p))

    def test_bounded_checkpoint_roundtrip(self):
        z=json.loads(Path("examples/bounded-job.json").read_bytes())
        a=go("graph-job",z);self.assertEqual(a["status"],"UNRESOLVED")
        nxt=a["evidence"]["resume_input"];nxt["budget"]=128
        b=go("graph-job",nxt);self.assertEqual(b["status"],"CERTIFIED")
        c=go("graph-job",dict(operation="verify-bounded",problem=z["problem"],certificate=b["evidence"]["result"]["certificate"]))
        self.assertEqual(c["status"],"CERTIFIED")

    def test_mass_modes(self):
        a=perform("carry",Path("examples/carry.json").read_bytes());self.assertEqual(a["evidence"]["positions"],[0,1,1000000000003])
        raw=Path("examples/symmetry.json").read_bytes()
        self.assertEqual(perform("symbolic",raw)["status"],"COMPUTED")
        self.assertEqual(perform("symmetry",raw)["status"],"REPLAYED")
        a=go("unbounded",dict(matrix=[[1]],rhs=[-1],dimension=1))
        self.assertEqual(a["status"],"UNRESOLVED")

@unittest.skipUnless(os.environ.get("XILONXS_ROOT"),"XilonXs adapter not configured")
class SAT(unittest.TestCase):
    def test_local_and_malformed(self):
        keys={"XILON_DRAT_TRIM":"","XILON_LRAT_CHECK":""}
        with patch.dict(os.environ,keys):
            for k in ("lrat","drat"):
                p=json.loads(Path(f"examples/sat-{k}.json").read_bytes())
                a=go("sat-"+k,p)
                self.assertEqual(a["status"],"VERIFIED_LOCAL")
                p["proof"]=p["proof"].splitlines()[0]+"\n"
                self.assertEqual(go("sat-"+k,p)["status"],"REJECTED")
    @unittest.skipUnless(os.environ.get("XILON_LRAT_CHECK") and os.environ.get("XILON_DRAT_TRIM"),"independent tools missing")
    def test_double_check(self):
        for k in ("lrat","drat"):
            a=perform("sat-"+k,Path(f"examples/sat-{k}.json").read_bytes())
            self.assertEqual(a["status"],"CERTIFIED")
            self.assertEqual(a["evidence"]["independent_checker"]["status"],"VERIFIED")
    @unittest.skipUnless(os.environ.get("XILON_EXTERNAL_FIXTURES") and os.environ.get("XILON_LRAT_CHECK"),"external fixture omitted")
    def test_real_disagreement_is_not_acceptance(self):
        p=Path(os.environ["XILON_EXTERNAL_FIXTURES"])
        a=go("sat-lrat",dict(format="lrat",cnf=(p/"uuf-30-1.cnf").read_text(),proof=(p/"uuf-30-1.lrat").read_text()))
        self.assertEqual(a["status"],"CHECKERS_DISAGREE")
        self.assertFalse(a["evidence"]["xilonxs"]["checks"]["verified"])
