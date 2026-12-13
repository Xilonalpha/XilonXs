"""Generate and independently replay a minimum rule-diff test suite."""
import schedule
from . import rule_diff
from .engines import can, sha, req, read_json, receipt, Missing
MAX_EFFECTS = 8
DIRECTIONS = ("before_to_after", "after_to_before")

def setup(problem):
    a,b=rule_diff.input_projects(problem)
    return {DIRECTIONS[0]:(a,b),DIRECTIONS[1]:(b,a)}

def combine(src, targets, mask):
    ids={r[0] for r in src[1]}
    add=[]
    for i,(_,a,b,c) in enumerate(targets):
        if not (mask>>i)&1: continue
        name="__rewind_neg_"+str(i)
        while name in ids: name+="_"
        ids.add(name)
        add.append((name,b,a,-c-1))
    return src[0],tuple(sorted(src[1]+tuple(add)))

def optimum(n, feasible):
    """Cover=partition: assign each effect to a single witnessing case; masks are downward closed."""
    f=set(feasible)
    dp=[()]+[None]*((1<<n)-1)
    for mask in range(1,1<<n):
        anchor=mask&-mask
        sub=mask
        while sub:
            if sub&anchor and sub in f and dp[mask^sub] is not None:
                p=tuple(sorted((sub,*dp[mask^sub])))
                if dp[mask] is None or (len(p),p)<(len(dp[mask]),dp[mask]):
                    dp[mask]=p
            sub=(sub-1)&mask
    req(dp[-1] is not None,"incomplete case coverage")
    return dp[-1]

def effects(dst, witnesses):
    names={x["rule"] for x in witnesses}
    return tuple(r for r in dst[1] if r[0] in names)

def solve(problem):
    diff=rule_diff.make(problem)
    jobs=setup(problem)
    ws=dict(zip(DIRECTIONS,[diff["old_only_witnesses"],diff["new_only_witnesses"]]))
    sizes={k:len(v) for k,v in ws.items()}
    if max(sizes.values())>MAX_EFFECTS:
        return None,{"summary":"Peste limita de 8 efecte într-un sens; nu declar un lot minim.","effects_by_direction":sizes}
    out={"format":"xilon-rewind/1","diff":diff["certificate"],"directions":{}}
    for k,(src,dst) in jobs.items():
        targets=effects(dst,ws[k])
        evidence=[schedule.solve(combine(src,targets,m)) for m in range(1,1<<len(targets))]
        selected=optimum(len(targets),[i for i,e in enumerate(evidence,1) if e["kind"]=="assignment"])
        out["directions"][k]={"subsets":evidence,"selected":list(selected)}
    if len(can({"problem":problem,"certificate":out}))>450000:
        return None,{"summary":"Dovada depășește limita de export; nu declar un lot minim.","effects_by_direction":sizes}
    return out,verify(problem,out)

def verify(problem,cert):
    req(type(cert) is dict and set(cert)=={"format","diff","directions"} and cert["format"]=="xilon-rewind/1","invalid certificate schema")
    diff=rule_diff.check(problem,cert["diff"])
    jobs=setup(problem)
    req(type(cert["directions"]) is dict and set(cert["directions"])==set(jobs),"incomplete directions")
    ws=dict(zip(DIRECTIONS,[diff["old_only_witnesses"],diff["new_only_witnesses"]]))
    exported=[]; mdata={}
    for k,(src,dst) in jobs.items():
        targets=effects(dst,ws[k]); n=len(targets)
        req(n<=MAX_EFFECTS,"effect limit")
        c=cert["directions"][k]
        req(type(c) is dict and set(c)=={"subsets","selected"},"invalid direction")
        leaves=c["subsets"]; split=c["selected"]
        req(type(leaves) is list and len(leaves)==(1<<n)-1,"incomplete subset proof")
        req(type(split) is list and all(type(m) is int and 0<m<=len(leaves) for m in split),"invalid subset choice")
        feasible=set()
        for m,e in enumerate(leaves,1):
            schedule.verify(combine(src,targets,m),e)
            if e["kind"]=="assignment": feasible.add(m)
        best=optimum(n,feasible)
        req(tuple(split)==best,"case suite is not the certified canonical minimum")
        mdata[k]=(n,feasible,len(best))
        for m in best:
            v=leaves[m-1]["values"]
            hit=[r[0] for r in targets if v[r[1]]-v[r[2]]>r[3]]
            exported.append({"direction":k,"values":v,"violated_rules":hit,
                             "accept_before":k==DIRECTIONS[0],"accept_after":k==DIRECTIONS[1]})
    nfx=sum(map(len,ws.values()))
    return dict(verdict=diff["verdict"],cases=exported,effects=nfx,minimum_tests=len(exported),
                summary=f"{nfx} efecte de reguli, demonstrate cu minimum {len(exported)} teste.",
                replay_input=dict(problem=problem,certificate=cert),
                _proof_input=mdata)

def cover_lower_cnf(n, feasible, k):
    full=(1<<n)-1
    # Slot i lists effects triggered by one case. A mask is realizable iff it
    # contains no minimal infeasible mask, since feasibility is downward-closed.
    forbidden=[m for m in range(1,full+1) if m not in feasible and
              all((m^(1<<j)) in feasible or m==(1<<j) for j in range(n) if (m>>j)&1)]
    clauses=[[i*n+j+1 for i in range(k)] for j in range(n)]
    for i in range(k):
        clauses.extend([-int(i*n+j+1) for j in range(n) if (m>>j)&1] for m in forbidden)
    return dict(numVars=n*k,clauses=clauses,comments=[])

def xilon_cross(mdata):
    import tempfile
    from pathlib import Path
    from .engines import ROOT, os, envdir, run, verified_bytes
    if not os.environ.get("XILONXS_ROOT"):
        return {"status":"NOT_CONFIGURED"}
    d=envdir("XILONXS_ROOT")
    problems={k:cover_lower_cnf(n,f,m-1) for k,(n,f,m) in mdata.items() if m>1}
    if not problems: return {"status":"NOT_NEEDED"}
    with tempfile.TemporaryDirectory() as loc:
        p=Path(loc)
        src=d/"src"/"engine"/"cdclSolver.ts"
        (p/"cdclSolver.mts").write_bytes(verified_bytes(src,"96a82e3070b049e9fec814303761f43d2c23b314",True))
        (p/"rewind_sat.mjs").write_bytes((ROOT/"unified"/"rewind_sat.mjs").read_bytes())
        ans=read_json(run([os.environ.get("XILON_NODE","node"),str(p/"rewind_sat.mjs")],stdin=can(problems),timeout=10).encode())
    req(type(ans) is dict and set(ans)==set(problems),"incomplete SAT cross-check")
    req(all(a.get("solver")!="SAT" for a in ans.values()),"SAT cross-check contradicted the lower bound")
    return {"status":"VERIFIED_RUP" if all(a["rup"] for a in ans.values()) else "UNRESOLVED",
            "checks":ans,"scope":"Lower bound only; feasibility of masks verified by the integer checker."}

def invoke(mode,raw):
    p=read_json(raw)
    if mode=="rewind":
        cert,e=solve(p)
        if cert is None:
            return receipt("studio/rewind","APPLIED","Finite rule effects for integer difference constraints","UNRESOLVED",raw,e)
    else:
        req(type(p) is dict and set(p)=={"problem","certificate"},"expected problem and certificate")
        e=verify(p["problem"],p["certificate"])
    md=e.pop("_proof_input")
    try:
        e["xilonxs"]=xilon_cross(md)
    except Missing:
        e["xilonxs"]={"status":"UNAVAILABLE"}
    return receipt("studio/rewind","APPLIED","Minimum for all individually violable target rows, by direction; not coverage of all possible behaviors.",
                   "CERTIFIED_MINIMUM",raw,e)
