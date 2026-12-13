import json,os,re,socket,subprocess,sys,time,unittest
from pathlib import Path
from unittest.mock import patch
from urllib.request import urlopen,Request
from urllib.error import HTTPError,URLError
from unified.engines import Missing,perform,read_json
from unified.launcher import BASE

def example(m):return (Path("examples")/BASE[m]).read_bytes()
bool_env=lambda k:bool(os.environ.get(k))

class Standalone(unittest.TestCase):
    def test_schedule_with_and_without_conflict(self):
        for f,kind in [("conflict.csv","conflict"),("feasible.csv","assignment")]:
            z=perform("schedule",(Path('examples')/f).read_bytes())
            self.assertEqual(z["status"],"CERTIFIED")
            self.assertEqual(z["evidence"]["certificate"]["kind"],kind)
    def test_strict_json(self):
        for raw in [b'{"input":[],"input":[]}', b'{"a":NaN}', b'{"a":1.1}']:
            with self.assertRaises(ValueError):read_json(raw)
    def test_fir_and_external_scope(self):
        z=perform("fir",b"");self.assertEqual(z["evidence"]["designs"],132)
        z=perform("clift",b"");self.assertEqual(z["status"],"REFERENCE_ONLY")
        self.assertFalse(z["evidence"]["replayed_this_run"])
    def test_missing_is_not_success(self):
        with patch.dict(os.environ,{"XILONXS_ROOT":""}):
            with self.assertRaises(Missing):perform("resolution",example("resolution"))
    def test_local_ui_and_post(self):
        with socket.socket() as s:
            s.bind(("127.0.0.1",0));port=s.getsockname()[1]
        url=f"http://127.0.0.1:{port}"
        p=subprocess.Popen([sys.executable,"run.py","studio","--port",str(port)],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        try:
            for _ in range(60):
                try:
                    html=urlopen(url,timeout=.25).read().decode();break
                except (URLError,TimeoutError):time.sleep(.03)
            else:self.fail("local dashboard did not start")
            self.assertIn("XILONAI / PROOF STUDIO",html)
            tok=re.search(r'const token="([^"]+)"',html)[1]
            raw=json.loads(urlopen(url+"/example/schedule").read())["input"].encode()
            with self.assertRaises(HTTPError) as e:
                urlopen(Request(url+"/run/schedule",data=raw),timeout=10)
            self.assertEqual(e.exception.code,403)
            z=json.loads(urlopen(Request(url+"/run/schedule",data=raw,headers={"X-Xilon-Session":tok}),timeout=10).read())
            self.assertEqual(z["status"],"CERTIFIED")
            self.assertEqual(z["evidence"]["certificate"]["kind"],"conflict")
        finally:p.terminate();p.wait(timeout=10)

class OptionalEngines(unittest.TestCase):
    @unittest.skipUnless(bool_env("XILONXS_ROOT"),"set XILONXS_ROOT to execute real XilonXs modules")
    def test_resolution_real_and_bad(self):
        raw=example("resolution")
        self.assertEqual(perform("resolution",raw)["status"],"CERTIFIED")
        z=json.loads(raw);z["trace"][2]["pivot"]=2
        self.assertEqual(perform("resolution",json.dumps(z).encode())["status"],"REJECTED")
    @unittest.skipUnless(bool_env("XILONAIMATE_ROOT"),"set XILONAIMATE_ROOT")
    def test_integer_and_historical_binomial(self):
        self.assertEqual(perform("integer",example("integer"))["evidence"]["claim"],"infeasible")
        z=perform("integer",b'{"dimension":1,"rows":[[1,2],[-1,-2]]}')
        self.assertEqual(z["evidence"]["witness"],[2])
        self.assertEqual(perform("binomial",b"")["evidence"]["nodes"],1272)
    @unittest.skipUnless(bool_env("XILON_LEAN"),"set XILON_LEAN to pinned Lean")
    def test_lean_both_outcomes(self):
        for p in ("conflict.csv","feasible.csv"):
            z=perform("schedule-lean",(Path("examples")/p).read_bytes())
            self.assertEqual(z["status"],"FORMALLY_VERIFIED")
            self.assertEqual(set(z["evidence"]["lean"]["axioms"]),{"propext","Quot.sound"} | ({"Classical.choice"} if p=="feasible.csv" else set()))
    @unittest.skipUnless(bool_env("XILON_ALLAGAN_ROOT"),"set compatible Allagan donor root and Lean")
    def test_lean_allagan_only_selected_lemma(self):
        z=perform("allagan",b"")
        self.assertIn("not the global conjecture",z["scope"])
        self.assertEqual(set(z["evidence"]["axioms"]),{"propext","Classical.choice","Quot.sound"})
    @unittest.skipUnless(bool_env("XILON_CLIFT_LEDGER"),"set pinned archived ledger")
    def test_clift_conditional_scope_only(self):
        z=perform("clift-scope",b"")
        self.assertEqual(z["evidence"]["star"],2290)
        self.assertEqual(z["evidence"]["other"],158)
        self.assertFalse(z["evidence"]["theorem_replayed"])
        self.assertEqual(z["evidence"]["independent_exclusions_added"],0)
