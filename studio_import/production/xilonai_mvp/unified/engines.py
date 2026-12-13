"""One receipt vocabulary; scientific result scopes and sources remain separate."""
from __future__ import annotations
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys,tempfile
import schedule
from fir.verify_global import check as fir_check

ROOT=Path(__file__).resolve().parents[1]
XS={
    "resolutionTraceVerifier": "8fdeef659ab58f0f80dbaed35db10f624353a4d1",
    "epistemicStatus": "98a93f11c2fdbc283427f6e518022ba870ca0cbe"
}
PINS={
    "verify_binomial.py":"196aa7919f17a98c7a21dfeb1bb9669bf180cf33a0c5d2a4fecd49051e0b671f",
    "binomial_certificate.json":"e42ba37ef79e80b4ddb367ef5211822436b8239bf301e76e9b0c2440d2f23404",
    "GlobalLightGate.lean":"740fbf48c7b7cd7c200adf21d230691c47daef37f6270579c7e53c9e6a51fd2e"
}
LINKS={
 "xilonxs":"https://github.com/Xilonalpha/XilonXs/tree/50c83aba7e3a8cd277486797cd32c5f1d73dc9e2",
 "native":"https://github.com/Xilonalpha/xilonaimate/tree/2b858962d1d8e7cc79d70c61759481dd530dfeb2",
 "allagan":"https://doi.org/10.5281/zenodo.25126731",
 "clift":"https://github.com/NeillClift/open-math-agents/blob/554e0aca60b41334032a737a14f9c8daa82a2a4f/research/knuth-stolarsky/lean/KnuthStolarsky.lean"
}
STD_LEAN={"propext","Classical.choice","Quot.sound"}

class Missing(Exception):pass

def sha(b):return hashlib.sha256(b).hexdigest()
def can(obj):return json.dumps(obj,ensure_ascii=True,sort_keys=True,separators=(',',':')).encode()
def req(flag,message):
    if not flag:raise ValueError(message)
def read_json(raw):
    req(len(raw)<=500_000,"JSON too large")
    def pairs(xs):
        d={}
        for k,v in xs:
            req(k not in d,"duplicate JSON key");d[k]=v
        return d
    def reject(s):raise ValueError("input requires exact integers")
    def num(s):req(len(s)<=18,"JSON integer too large");return int(s)
    return json.loads(raw,object_pairs_hook=pairs,parse_int=num,parse_float=reject,parse_constant=reject)

def run(args,cwd=None,stdin=None,timeout=60,extra=None):
    e=dict(os.environ);e.pop("PYTHONOPTIMIZE",None)
    if extra:e.update(extra)
    try:
        p=subprocess.run(args,cwd=cwd,input=stdin,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=timeout,env=e,check=False)
    except FileNotFoundError as ex:raise Missing("Executable not installed: "+Path(args[0]).name) from ex
    except subprocess.TimeoutExpired as ex:raise Missing("Verification timed out; no verdict") from ex
    out=p.stdout.decode("utf-8","replace")
    if p.returncode:raise ValueError("Verifier stopped: "+out[-1200:])
    return out.strip()

def envdir(key):
    v=os.environ.get(key)
    if not v or not Path(v).is_dir():raise Missing("Configure "+key+" to enable this engine")
    return Path(v).resolve()

def verified_bytes(path,digest,git=False):
    if not path.is_file():raise Missing("Missing pinned source: "+path.name)
    dat=path.read_bytes()
    actual=(hashlib.sha1(b"blob "+str(len(dat)).encode()+b"\0"+dat).hexdigest() if git else sha(dat))
    req(actual==digest,"Source hash mismatch: "+path.name)
    return dat

def xilonxs(req_obj):
    d=envdir("XILONXS_ROOT")
    node=os.environ.get("XILON_NODE","node")
    with tempfile.TemporaryDirectory() as loc:
        p=Path(loc)
        for n,h in XS.items():
            (p/(n+".mts")).write_bytes(verified_bytes(d/"src"/"core"/(n+".ts"),h,True))
        shutil.copyfile(ROOT/"unified"/"xs_bridge.mjs",p/"bridge.mjs")
        return read_json(run([node,str(p/"bridge.mjs")],stdin=can(req_obj),timeout=15).encode())

def receipt(engine,category,scope,status,raw,evidence=None,source=None):
    return {"schema":"xilon-unified/1","engine":engine,"category":category,"scope":scope,
            "status":status,"input_sha256":sha(raw),"evidence":evidence,"source":source}

def solve_schedule(raw,formal=False):
    data=schedule.project(raw.decode("utf-8-sig"))
    doc=schedule.solve(data)
    outcome=schedule.verify(data,doc)
    e={"summary":schedule.explain(data,doc),"certificate":doc,"checker_result":outcome,"epistemic_status":None}
    if formal:e["lean"]=formal_schedule(data,doc)
    try:
        flags={"internalVerifierExecuted":True,"internalVerifierPassed":True}
        if formal:flags.update(lean4CompiledCleanly=True,lean4ZeroSorryAndStandardAxioms=True,lean4TheoremRef=e["lean"]["theorem"])
        e["epistemic_status"]=xilonxs({"op":"status","evidence":flags})["status"]
    except Missing:
        pass
    return receipt("mvp-0.2/schedule","APPLIED","CSV difference constraints; all variables integer","FORMALLY_VERIFIED" if formal else "CERTIFIED",raw,e)

def lean_axioms(out,theorem):
    m=re.findall(r"^'"+re.escape(theorem)+r"' depends on axioms: \[([^\]]*)\]\s*$",out,re.M)
    no=re.findall(r"^'"+re.escape(theorem)+r"' does not depend on any axioms\s*$",out,re.M)
    req(len(m)+len(no)==1,"Lean did not return exact axiom evidence for "+theorem)
    a=[t.strip() for t in m[0].split(",") if t.strip()] if m else []
    req(set(a)<=STD_LEAN,"Unexpected axiom: "+", ".join(sorted(set(a)-STD_LEAN)))
    return a

def lean_version(exe):
    v=run([exe,"--version"],timeout=10)
    req(re.search(r"Lean \(version 4\.33\.1(?:,|\s|\))",v),"Expected pinned Lean 4.33.1")
    return v

def formal_schedule(data,doc):
    names,rules=data
    p={n:f"x{i}" for i,n in enumerate(names)}
    theorem="XilonIntegrated.schedule_result"
    def f(row):
        _,a,b,k=row;return f"({p[a]} - {p[b]} ≤ ({k} : Int))"
    if doc["kind"]=="conflict":
        ids=set(doc["rule_ids"])
        ass=" ".join(f"(h{i} : {f(row)})" for i,row in enumerate(rules) if row[0] in ids)
        decl=f"theorem schedule_result ({' '.join(p.values())} : Int) {ass} : False := by omega"
    else:
        decl=f"theorem schedule_result : ∃ ({' '.join(p.values())} : Int), "+" ∧ ".join(map(f,rules))+" := by\n"
        decl+="  refine ⟨"+", ".join(str(doc["values"][x]) for x in names)+", ?_⟩\n  omega"
    src="import Lean\nnamespace XilonIntegrated\n"+decl+"\nend XilonIntegrated\n#print axioms "+theorem+"\n"
    exe=os.environ.get("XILON_LEAN","lean")
    version=lean_version(exe)
    with tempfile.TemporaryDirectory() as d:
        path=Path(d)/"Generated.lean";path.write_text(src)
        out=run([exe,str(path)],timeout=30)
    return dict(theorem=theorem,axioms=lean_axioms(out,theorem),toolchain=version,source=src,source_sha256=sha(src.encode()))

def resolution(raw):
    z=read_json(raw)
    req(type(z) is dict and set(z)=={"input","trace","width"},"expected input, trace, width")
    i,t,w=z["input"],z["trace"],z["width"]
    req(type(w) is int and 0<=w<=256 and type(i) is list and type(t) is list and len(i)<=3000 and len(t)<=5000,"resolution budget")
    req(all(type(c) is list and len(c)<=256 for c in i) and all(type(x) is dict and type(x.get("clause")) is list and len(x["clause"])<=256 for x in t),"invalid clause")
    answer=xilonxs(dict(op="resolution",**z))
    return receipt("xilonxs/resolution-trace","APPLIED","Refutation for supplied CNF at stated width bound",
                   "CERTIFIED" if answer["accepted"] else "REJECTED",raw,answer,LINKS["xilonxs"])

def binomial():
    p=envdir("XILONAIMATE_ROOT")/"proof"
    raw=verified_bytes(p/"binomial_certificate.json",PINS["binomial_certificate.json"])
    with tempfile.TemporaryDirectory() as d:
        loc=Path(d)
        (loc/"binomial_certificate.json").write_bytes(raw)
        (loc/"verify_binomial.py").write_bytes(verified_bytes(p/"verify_binomial.py",PINS["verify_binomial.py"]))
        run([sys.executable,"-E",str(loc/"verify_binomial.py")],cwd=loc,timeout=30)
        z=read_json((loc/"binomial_verification.json").read_bytes())
    req(z["total_nodes"]==1272 and z["control"]["weight"]==512,"unexpected binomial report")
    return receipt("xilonaimate/binomial-replay","INDEPENDENT_RESEARCH","Positive binary-binomial products, not the general Knuth–Stolarsky conjecture",
                   "CERTIFIED",raw,{"nodes":1272,"control":z["control"],"mode":"Python normal; pinned historical certificate only"},LINKS["native"])

def allagan():
    d=envdir("XILON_ALLAGAN_ROOT");exe=os.environ.get("XILON_LEAN","lean")
    version=lean_version(exe)
    raw=verified_bytes(d/"GlobalLightGate.lean",PINS["GlobalLightGate.lean"])
    req((d/".proof").is_dir(),"missing compatible Allagan donor objects")
    path_env=os.environ.get("XILON_LEAN_PATH","")
    if not path_env:
        path_env=os.pathsep.join(str((p/".lake/build/lib/lean").resolve()) for p in (d/".lake/packages").glob("*") if (p/".lake/build/lib/lean").is_dir())
    lp=str(d/".proof")+((os.pathsep+path_env) if path_env else "")
    # Compile a pinned source module, using trusted compatible donor objects.
    with tempfile.TemporaryDirectory() as loc:
        path=Path(loc)/"GlobalLightGate.lean";path.write_bytes(raw)
        out=run([exe,str(path)],cwd=loc,extra={"LEAN_PATH":lp},timeout=90)
    t="XILONAI.PositiveSource.global_zero_run"
    return receipt("allagan/lean-scalar-bound","INDEPENDENT_RESEARCH","One Allagan reduction lemma, not the global conjecture or a clean dependency rebuild",
          "FORMALLY_VERIFIED",raw,{"theorem":t,"axioms":lean_axioms(out,t),"toolchain":version,"trusted_compatible_donor":True},LINKS["allagan"])

def external():
    return receipt("clift/external-reference","EXTERNAL_RESEARCH","External general Knuth–Stolarsky proof, not an XILONAI dependency",
                   "REFERENCE_ONLY",LINKS["clift"].encode(),{"author":"Neill Clift","replayed_this_run":False},LINKS["clift"])

def fir():
    p=ROOT/"fir";raw=(p/"reference.json").read_bytes()
    outcomes=fir_check(raw,json.loads((p/"global-certificate.json").read_bytes()))
    return receipt("mvp-0.2/fir","APPLIED","Frozen FIR calibration dataset, before final rounding",
                   "CERTIFIED",raw,{"filters":len(outcomes),"designs":sum(map(len,outcomes.values()))})

def perform(mode,raw):
    if mode in ('production','production-replay'):
        import production
        z=read_json(raw)
        if mode=='production':
            out=production.solve(z)
            return receipt('mvp-0.2/production','APPLIED','Multi-period production',out['status'],raw,out)
        ok=production.verify(z['problem'],z['certificate'])
        return receipt('mvp-0.2/production-replay','APPLIED','Production certificate','CERTIFIED' if ok else 'REJECTED',raw,{'verified':ok})
    if mode in ('transport','transport-replay'):
        import transport
        z=read_json(raw)
        if mode=='transport':
            out=transport.solve(z)
            return receipt('mvp-0.2/transport','APPLIED','Capacitated transportation',out['status'],raw,out)
        ok=transport.verify(z['problem'],z['certificate'])
        return receipt('mvp-0.2/transport-replay','APPLIED','Residual dual or cut check','CERTIFIED' if ok else 'REJECTED',raw,{'verified':ok})
    if mode in ('allocation','allocation-replay'):
        import allocation
        z=read_json(raw)
        if mode=='allocation':
            out=allocation.solve(z)
            return receipt('mvp-0.2/allocation','APPLIED','Single demand, integer capacities and constant unit costs',out['status'],raw,out)
        ok=allocation.verify(z['problem'],z['certificate'])
        return receipt('mvp-0.2/allocation-replay','APPLIED','Exact primal-dual allocation check','CERTIFIED' if ok else 'REJECTED',raw,{'verified':ok})
    if mode in ("adaptive-job","optimize-job","pareto-job","signed-job","batch-job","parallel-job"):
        from .merged import invoke
        return invoke(mode,raw)
    if mode in ("rule-diff","rule-diff-replay"):
        from .rule_diff import invoke
        return invoke(mode,raw)
    if mode in ("exact-job","structural-job","combinatorics-job","orchestrate-job"):
        from .massive import invoke
        return invoke("graph-job",raw)
    if mode in ("sat-lrat","sat-drat"):
        from .sat_proof import check
        return check(mode,raw)
    if mode in ("carry","symbolic","symmetry","unbounded","graph-job","save-job"):
        from .massive import invoke
        return invoke(mode,raw)
    if mode in ("addition-chain","resolution-width"):
        from .xs_tools import invoke
        return invoke(mode,raw)
    if mode=="schedule":return solve_schedule(raw)
    if mode in ("sparse","diophantine","affine"):
        from .extensions import primary
        return primary(mode,raw)
    if mode in ("shifts","shifts-start","shifts-resume"):
        from .extensions import symbolic
        return symbolic(mode,raw)
    if mode=="schedule-lean":return solve_schedule(raw,True)
    if mode=="resolution":return resolution(raw)
    if mode=="integer":return integer_polyhedron(raw)
    if mode=="binomial":return binomial()
    if mode=="allagan":return allagan()
    if mode=="clift":return external()
    if mode=="clift-scope":return clift_scope()
    if mode=="fir":return fir()
    raise ValueError("unknown module")

def integer_polyhedron(raw):
    z=read_json(raw)
    req(type(z) is dict and set(z)=={"dimension","rows"},"expected dimension and rows")
    n,rows=z["dimension"],z["rows"]
    req(type(n) is int and 1<=n<=8 and type(rows) is list and 1<=len(rows)<=80,"polyhedron budget")
    req(all(type(r) is list and len(r)==n+1 and all(type(x) is int and abs(x)<=10**9 for x in r) for r in rows),"each row must contain dimension coefficients and one RHS")
    lin=envdir("XILONAIMATE_ROOT")/"xilon_proof_engine"/"linear.py"
    source=verified_bytes(lin,"590f4fc8cb4e8ddf504dd9c3a8dbc7bc4b5c5b42",True)
    with tempfile.TemporaryDirectory() as loc:
        p=Path(loc)
        (p/"linear.py").write_bytes(source)
        shutil.copyfile(ROOT/"unified"/"integer_worker.py",p/"worker.py")
        try:
            out=run([sys.executable,"-E",str(p/"worker.py")],stdin=can(z),cwd=p,timeout=18)
        except Missing:
            return receipt("xilonaimate/integer-polyhedron","APPLIED","Integer linear inequalities; no finite variable box required","UNRESOLVED",raw,source=LINKS["native"])
    result=read_json(out.encode())
    return receipt("xilonaimate/integer-polyhedron","APPLIED","Integer linear inequalities; no finite variable box required",result["status"],raw,result,LINKS["native"])

def clift_scope():
    source=envdir("XILONAIMATE_ROOT")/"xilon_external_replay"
    loc=os.environ.get("XILON_CLIFT_LEDGER")
    if not loc:raise Missing("Configure XILON_CLIFT_LEDGER with the designated archived CSV")
    raw=verified_bytes(Path(loc),"2f9d053f656d208294adcc444463eb5c4210e49a68522bf7ebfeb01f562f8740")
    pins={"classify.py":"2422924f8b18bdf9f368790a91fc91b744f87366","check_scope.mjs":"af9681d2cf6ae7185066e851dc70aeceb6532995",
          "star-scope.json":"b450c73f1ef04141b58c91ae76e6719f9e69d071"}
    with tempfile.TemporaryDirectory() as loc:
        p=Path(loc);(p/"ledger.csv").write_bytes(raw)
        for f,d in pins.items():(p/f).write_bytes(verified_bytes(source/f,d,True))
        a=read_json(run([sys.executable,"-E",str(p/"classify.py"),str(p/"ledger.csv"),"--ids"],timeout=20).encode())
        b=read_json(run([os.environ.get("XILON_NODE","node"),str(p/"check_scope.mjs"),str(p/"ledger.csv"),str(p/"star-scope.json")],timeout=20).encode())
        expected=read_json((p/"star-scope.json").read_bytes())
    req(a==expected and b=={k:a[k] for k in ("inventory","star","other","open")},"scope classifiers disagree")
    return receipt("clift/conditional-scope","EXTERNAL_RESEARCH","Double replay of star membership in the historical restricted ledger; does not replay the theorem",
                   "CONDITIONAL_SCOPE_CHECKED",raw,dict(b,theorem_replayed=False,independent_exclusions_added=0),LINKS["clift"])
