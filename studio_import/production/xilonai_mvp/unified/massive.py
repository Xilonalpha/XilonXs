"""Checked access to the modules recovered from the parallel massive build."""
from pathlib import Path
import copy,os,sqlite3
from contextlib import closing
import carry,graph,service,solver,symbolic,symmetry,unbounded
from .engines import read_json, req, receipt, integer_polyhedron, can, Missing, ROOT

FIELDS={"graph":{"operation","problem"},"bounded":{"operation","problem","budget","checkpoint"},
        "verify-graph":{"operation","problem","certificate"},"verify-bounded":{"operation","problem","certificate"}}
EXTRA={
 "structural":{"operation","problem"}, "combinatorics":{"operation","problem"},
 "verify-combinatorics":{"operation","problem","certificate"}, "orchestrate":{"operation","problem","budget","checkpoint"},
 "exact-certificate":{"operation","problem","budget"}, "verify-exact-certificate":{"operation","problem","certificate"}
}
FIELDS.update(EXTRA)
def verify_job(z):
    req(type(z) is dict and type(z.get("operation")) is str and z["operation"] in FIELDS,"unknown job operation")
    op=z["operation"]
    req(set(z)<=FIELDS[op] and type(z.get("problem")) is dict,"invalid job")
    p=z["problem"]
    if op in EXTRA:
        if op.startswith("verify-"):req("certificate" in z,"certificate required")
        return op,p
    if op in ("graph","verify-graph"):
        req(type(p.get("n")) is int and 1<=p["n"]<=300 and type(p.get("edges")) is list and len(p["edges"])<=6000,"graph budget")
    else:
        solver.validate(p)
        if op=="bounded":req(type(z.get("budget",1000)) is int and 1<=z.get("budget",1000)<=2500,"job step budget is 1–2500")
    if op.startswith("verify-"):req(type(z.get("certificate")) is dict,"certificate required")
    return op,p

def job_result(z,path=None):
    op,p=verify_job(z)
    # The checkpoint implementation updates its own tree in place.
    q=copy.deepcopy(z)
    if op in EXTRA:
        from .certified_branch import process
        status,res=process(op,q,p)
        if path is not None:
            import hashlib
            data=service.canonical(z);key=hashlib.sha256(data.encode()).hexdigest()
            with closing(sqlite3.connect(path)) as db, db:
                db.execute("CREATE TABLE IF NOT EXISTS jobs (id TEXT PRIMARY KEY, request TEXT NOT NULL, result TEXT NOT NULL)")
                db.execute("INSERT OR REPLACE INTO jobs VALUES (?,?,?)",(key,data,service.canonical(dict(status=status,evidence=res))))
            res["job_id"]=key
        return status,res
    res={"result":service.dispatch(q)}
    out=res["result"]
    if op=="graph":
        req(graph.verify(p,out),"invalid path witness");status="CERTIFIED"
    elif op=="verify-graph":
        req(out.get("verified") is True,"graph not verified");status="CERTIFIED"
    elif op=="verify-bounded":
        req(out.get("status")=="CERTIFIED","not a closed proof");status="CERTIFIED"
    else:
        status=out.get("status");req(status in {"CERTIFIED","WITNESS","UNRESOLVED"},"bad job result")
        if status=="WITNESS":
            pt=out["point"]
            req(len(pt)==len(p["box"]) and all(type(x) is int and l<=x<=h for x,(l,h) in zip(pt,p["box"])),"witness outside box")
            req(all(sum(a*x for a,x in zip(r,pt))<=r[-1] for r in p["rows"]),"witness violates constraints")
        elif status=="UNRESOLVED":
            res["resume_input"]={"operation":"bounded","problem":p,"checkpoint":out["checkpoint"],"budget":z.get("budget",1000)}
    if path is not None:
        import hashlib
        data=service.canonical(z);key=hashlib.sha256(data.encode()).hexdigest()
        with closing(sqlite3.connect(path)) as db, db:
            db.execute("CREATE TABLE IF NOT EXISTS jobs (id TEXT PRIMARY KEY, request TEXT NOT NULL, result TEXT NOT NULL)")
            db.execute("INSERT OR REPLACE INTO jobs VALUES (?,?,?)",(key,data,service.canonical(dict(status=status,evidence=res))))
        res["job_id"]=key
    return status,res

def invoke(mode,raw):
    z=read_json(raw);req(type(z) is dict,"expected JSON")
    engine="mvp-0.2/"+mode; status="COMPUTED"
    if mode in ("graph-job","save-job"):
        db=None
        if mode=="save-job":
            db=Path(os.environ.get("XILON_JOBS_DB",str(ROOT/"jobs.sqlite"))).resolve()
        status,e=job_result(z,db)
        op=z["operation"]
        cat="INDEPENDENT_RESEARCH" if op in ("combinatorics","verify-combinatorics") else "APPLIED"
        desc={
          "graph":"Shortest paths with nonnegative weights",
          "verify-graph":"Verify shortest path labels",
          "bounded":"Bounded integer search with resumable proof",
          "verify-bounded":"Verify bounded integer proof",
          "structural":"Isomorphism confined to functional digraphs",
          "combinatorics":"Finite orbit benchmark, not full Allagan completion count",
          "verify-combinatorics":"Replay of finite orbit benchmark",
          "orchestrate":"Bounded integer search with explicit elimination and checkpoint",
          "exact-certificate":"Explicit independently replayed integer cutting planes",
          "verify-exact-certificate":"Verification of explicit integer cutting planes",
        }[op]
        return receipt(engine+"/"+op,cat,desc,status,raw,e)
    if mode=="carry":
        req(set(z)=={"terms"} and type(z["terms"]) is list and 1<=len(z["terms"])<=2000,"expected sparse terms")
        t=z["terms"];r=carry.normalize(t)
        if len(t)+r["weight"]>4096:return receipt(engine,"APPLIED","Sparse nonnegative binary terms","UNRESOLVED",raw,{"detail":"checker capacity"})
        req(carry.verify(t,r),"carry replay did not verify")
        return receipt(engine,"APPLIED","Sparse nonnegative binary terms; exact positions of ones","CERTIFIED",raw,r)
    if mode in ("symbolic","symmetry"):
        req(set(z)=={"terms","dimension"} and type(z["terms"]) is list and len(z["terms"])<=300,"polynomial budget")
        t,n=z["terms"],z["dimension"]
        if mode=="symbolic":out={"canonical":symbolic.canonical(t,n)}
        else:
            out=symmetry.orbit(t,n)
            if out["status"]=="EXACT":
                req(symmetry.verify(t,n,out),"orbit replay failed")
                status="REPLAYED"
            else:status="UNRESOLVED"
        scope="Sparse integer polynomials; symmetry restricted to coordinate permutations"
        return receipt(engine,"APPLIED",scope,status,raw,out)
    req(mode=="unbounded" and set(z)=={"matrix","rhs","dimension"},"expected matrix, rhs, dimension")
    A,b,n=z["matrix"],z["rhs"],z["dimension"]
    req(type(n) is int and 1<=n<=12 and type(A) is list and 1<=len(A)<=80 and type(b) is list,"integer inequality budget")
    q=unbounded.solve(A,b,n,3000)
    status=q["status"]
    cross=None
    if status!="UNRESOLVED":
        req(unbounded.verify(A,b,n,q,3000),"elimination replay failed")
        if n<=8 and all(abs(x)<=10**9 for a in A for x in a) and all(abs(x)<=10**9 for x in b):
            try:
                v=integer_polyhedron(can({"dimension":n,"rows":[a+[r] for a,r in zip(A,b)]}))
            except Missing:v=None
            if v and v["status"]=="CERTIFIED":
                cross=v["evidence"]
                claim="infeasible" if status=="CERTIFIED_INFEASIBLE" else "feasible"
                req(cross["claim"]==claim,"exact engines disagree")
    return receipt(engine,"APPLIED","Incomplete integer pruning; no contradiction is not evidence of feasibility",
          ("CERTIFIED" if cross or status=="WITNESS" else "REPLAYED" if status=="CERTIFIED_INFEASIBLE" else "UNRESOLVED"),raw,
          {"elimination":q,"independent_cross_check":cross})
