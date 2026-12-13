"""Reproducible, bounded numerical regression pilot for two pinned XilonXs commits."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import tempfile

from . import rewind
from .engines import ROOT, Missing, can, envdir, read_json, receipt, req, run, sha

BEFORE="0a74dd221a9f0efb49094cbcd017377879565b1a"
AFTER="50c83aba7e3a8cd277486797cd32c5f1d73dc9e2"
PINS={
    "before":(BEFORE,"src/core/exactResolutionWidth.ts","213cc764bcab59d20f4fb368316a1f7c4a84edf4a4be0e924130007c66ddec59"),
    "after":(AFTER,"src/core/exactResolutionWidth.ts","b88617cf2d88ffe86297f77679d8a89d0a9fe805f4f8f549320c03bc78a4cf77"),
    "trace":(AFTER,"src/core/resolutionTraceVerifier.ts","6930cc638dc2a88c6ad49674f67e8e9b3af380855e03f768b8697d0ee7969bbf"),
}
SIZES=(8,32,128)
HEADER="rule,lhs,rhs,max_gap\n"

def required(n):
    return n*(n-1)//2+1

def problem():
    def csv(old):
        return HEADER+"".join(f"gaseste_dovada_n{n},origine,buget_perechi,{-required(n) if old else -1}\n" for n in SIZES)
    return dict(before_csv=csv(True),after_csv=csv(False))

def fixture(n,early=False):
    return [[1],[-1]]+[[i] for i in range(2,n+1)] if early else [[i] for i in range(1,n+1)]+[[-1]]

def jobs():
    out=[]
    for n in SIZES:
        for b in sorted({1,required(n)-1,required(n),required(n)+1}):
            out.append(dict(fixture=f"n{n}",budget=b,input=fixture(n)))
    # Early contradictory units are a non-change control.
    for b in [1,required(8)]:
        out.append(dict(fixture="control",budget=b,input=fixture(8,True)))
    return out

def predict(p,b,n,key):
    # All pre-final pairs are disjoint in the late-conflict fixture. The old
    # loop nevertheless counts every one; the new loop skips them.
    need=1 if key=="after" or p=="control" else required(n)
    return ("REFUTED",need) if b>=need else ("UNKNOWN",b+1)

def check_rows(js,rows):
    req(type(rows) is list and len(rows)==len(js),"incomplete runtime replay")
    for job,row in zip(js,rows,strict=True):
        f,b=job["fixture"],job["budget"]
        req((row["fixture"],row["budget"])==(f,b),"fixture order changed")
        n=8 if f=="control" else int(f[1:])
        for k in ("before","after"):
            status,pairs=predict(f,b,n,k)
            r=row[k]
            req((r["status"],r["pairs"])==(status,pairs),"observed behavior differed from model")
            req(r["unit_check"] is (status=="REFUTED"),"independent unit proof check failed")
            req(r["trace_check"] is (True if k=="after" and status=="REFUTED" else None),"trace proof check failed")
    return rows

def pilot():
    src=envdir("XILONXS_ROOT")
    js=jobs()
    with tempfile.TemporaryDirectory() as d:
        path=Path(d)
        for name,(rev,rel,digest) in PINS.items():
            try:
                dat=subprocess.run(["git","-C",str(src),"show",f"{rev}:{rel}"],
                                   stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=10).stdout
            except (subprocess.SubprocessError, FileNotFoundError) as err:
                raise Missing("Este necesar checkout-ul local XilonXs cu ambele commituri și Git.") from err
            req(sha(dat)==digest,f"wrong pinned source for {name}")
            (path/f"{name}.mts").write_bytes(dat)
        script=path/"run.mjs"
        shutil.copyfile(ROOT/"unified"/"xs_budget_runner.mjs",script)
        observed=read_json(run([os.environ.get("XILON_NODE","node"),str(script)],
                               stdin=can(js),timeout=15))
    check_rows(js,observed)
    p=problem()
    cert,e=rewind.solve(p)
    req(cert is not None,"minimum proof missing")
    req(e["effects"]==len(SIZES) and e["minimum_tests"]==1,"unexpected minimum suite")
    # Integer difference constraints have a translation-invariant origin.
    v=e["cases"][0]["values"]
    budget=v["buget_perechi"]-v["origine"]
    # Rewind's canonical integer witness can be below the contractual positive
    # domain only if common domain bounds were lost.
    req(budget==1,"wrong operational witness")
    for n in SIZES:
        row=next(r for r in observed if r["fixture"]==f"n{n}" and r["budget"]==budget)
        req((row["before"]["status"],row["after"]["status"])==("UNKNOWN","REFUTED"),
            "suite outcome did not reproduce on both engines")
    summary={"kind":"xilon-xs-pair-budget-pilot/1","before_commit":BEFORE,"after_commit":AFTER,
        "runtime_runs":2*len(observed),"observed":observed,"thresholds":{str(n):{"before":required(n),"after":1} for n in SIZES},
        "rewind":{"effects":e["effects"],"minimum_budget_settings":e["minimum_tests"],"chosen_budget":budget,
                  "scope":"Three declared fixture requirements, not exhaustive XilonXs behavior.","replay_input":e["replay_input"]},
        "note":"UNKNOWN means no result at that budget, not satisfiable. Pair counts are not wall-clock measurements."}
    return summary

def invoke(raw):
    req(raw==b"","pilot uses only pinned fixtures")
    e=pilot()
    e["summary"]="Pilot XilonXs: 3 efecte reproduse la un singur buget; 28 de execuții verificate."
    e["replay_input"]=e["rewind"]["replay_input"]
    return receipt("studio/rewind-pilot-xs","APPLIED",
                   "Pinned XilonXs commits and declared contradictory-unit fixtures only.",
                   "VERIFIED_PILOT",raw,e,{"before":BEFORE,"after":AFTER})

if __name__=="__main__":
    print(json.dumps(pilot(),ensure_ascii=False,indent=2))
