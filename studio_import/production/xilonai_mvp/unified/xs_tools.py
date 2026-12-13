"""Small adapters for upstream XilonXs algorithms, without copying its source into the release."""
from pathlib import Path
import os,re,shutil,tempfile
from .engines import can, envdir, read_json, req, run, receipt, verified_bytes, ROOT, LINKS, Missing

PINS={
 "certifiedResolutionEngine":"9776e983869e074c5817ebb66042d11179da0c48",
 "exactResolutionWidth":"2d17cf4ba0d312f92865ccb0d81fe03c9e83d434",
 "resolutionLowerBound":"ed91f0259be22d8a1bf6688838455a7949bbb65b",
 "resolutionTraceVerifier":"8fdeef659ab58f0f80dbaed35db10f624353a4d1",
 "trustedKernelChecker":"067b6935f2e99d7a2468f54694372aaf8e211e19"
}
WIDTH_FILES=tuple(k for k in PINS if k!="trustedKernelChecker")

def upstream(kind,z):
    root=envdir("XILONXS_ROOT")/"src/core"
    files=("trustedKernelChecker",) if kind=="chain" else WIDTH_FILES
    with tempfile.TemporaryDirectory() as loc:
        p=Path(loc)
        for n in files:
            text=verified_bytes(root/(n+".ts"),PINS[n],True).decode()
            # This adaptation changes only local runtime import specifiers.
            for dep in files:
                text=text.replace("from './"+dep+"';","from './"+dep+".mts';")
            (p/(n+".mts")).write_text(text)
        shutil.copyfile(ROOT/"unified"/"xs_algorithms.mjs",p/"bridge.mjs")
        out=run([os.environ.get("XILON_NODE","node"),str(p/"bridge.mjs")],cwd=p,stdin=can(dict(z,op=kind)),timeout=15)
    return read_json(out.encode())

def check_chain(z):
    req(set(z)=={"chain"} and type(z["chain"]) is list and 1<=len(z["chain"])<=256,"Expected 1–256 decimal strings")
    xs=z["chain"]
    req(all(type(v) is str and re.fullmatch(r"[1-9][0-9]{0,299}",v) for v in xs),"Use positive canonical decimal strings (up to 300 digits)")
    cert=upstream("chain",z)
    vals=list(map(int,xs))
    ok=vals[0]==1
    seen={vals[0]}
    for i,x in enumerate(vals[1:],1):
        if not ok or x<=vals[i-1] or not any(x-a in seen for a in seen):ok=False;break
        seen.add(x)
    req((cert["status"]=="VALID")==ok,"The two chain checkers disagree")
    return "CERTIFIED" if ok else "REJECTED",{
      "xilonxs":cert,"independently_checked_chain_membership":True,
      "metrics":(dict(additions=len(vals)-1,small_steps=len(vals)-vals[-1].bit_length(),
                      last=xs[-1],weight=vals[-1].bit_count()) if ok else None)
    }

def check_width(z):
    req(set(z)=={"input","max_width"} and type(z["input"]) is list and type(z["max_width"]) is int and 0<=z["max_width"]<=6,"Expected input and max_width (0–6)")
    f=z["input"]
    req(len(f)<=180 and all(type(c) is list and len(c)<=50 and all(type(x) is int and 0<abs(x)<=50 for x in c) for c in f),"CNF exceeds demo limits")
    a=upstream("width",z)
    stat={"CERTIFIED_EXACT_MINIMUM":"CERTIFIED","CERTIFIED_LOWER_BOUND":"CERTIFIED_LOWER_BOUND","UNKNOWN":"UNRESOLVED","INVALID_CERTIFICATE":"REJECTED"}.get(a["status"])
    req(stat is not None,"unknown width result")
    return stat,a

def invoke(mode,raw):
    z=read_json(raw);req(type(z) is dict,"expected JSON")
    kind="chain" if mode=="addition-chain" else "width"
    engine="xilonxs/addition-chain" if kind=="chain" else "xilonxs/certified-resolution-width"
    scope=("Specific addition-chain witness, not shortest length or a universal bound" if kind=="chain" else
           "Resolution width includes axioms. A lower bound is not a SAT verdict.")
    try:
        status,evidence=check_chain(z) if kind=="chain" else check_width(z)
    except Missing as e:
        if "timed out" not in str(e):raise
        status,evidence="UNRESOLVED",{"detail":"time limit; no result"}
    return receipt(engine,"APPLIED",scope,status,raw,evidence,LINKS["xilonxs"])
