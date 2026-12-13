"""Read-only pinned XilonXs SAT-proof checkers and optional independent replay."""
from pathlib import Path
import os,re,shutil,tempfile,subprocess
from .engines import ROOT,LINKS,Missing,can,envdir,read_json,receipt,req,run,verified_bytes

PINS={
 "src/core/dratLratEngine.ts":"e6ad54ec8df5bef4dc4c347b7d0e79d9d5bd14b2",
 "src/engine/cdclSolver.ts":"96a82e3070b049e9fec814303761f43d2c23b314"
}
UPSTREAM="https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985"

def compare_ext(kind,loc):
    exe=os.environ.get("XILON_LRAT_CHECK" if kind=="lrat" else "XILON_DRAT_TRIM")
    if not exe:return {"status":"NOT_CONFIGURED"}
    if not Path(exe).is_absolute() or not Path(exe).is_file():return {"status":"UNAVAILABLE","detail":"Configured checker must be an absolute executable path"}
    try:
        p=subprocess.run([exe,str(loc/"formula.cnf"),str(loc/("certificate."+kind))],
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=12,check=False)
    except (OSError,subprocess.TimeoutExpired):return {"status":"UNAVAILABLE"}
    o=p.stdout.decode("utf-8","replace").replace("\r","\n")
    marker="c" if kind=="lrat" else "s"
    accepted=p.returncode==0 and re.search(r"^"+marker+r"[ \t]+VERIFIED[ \t]*$",o,re.M) is not None
    if accepted:return {"status":"VERIFIED","expected_protocol_source":UPSTREAM,"executable_sha256":__import__('hashlib').sha256(Path(exe).read_bytes()).hexdigest()}
    if re.search(r"^"+marker+r"[ \t]+(NOT VERIFIED|INVALID)[ \t]*$",o,re.M):return {"status":"REJECTED","exit_code":p.returncode}
    return {"status":"NO_VERDICT","exit_code":p.returncode}

def check(mode,raw):
    u=read_json(raw)
    req(type(u) is dict and set(u)=={"cnf","proof","format"},"expected cnf, proof and format")
    kind=u["format"];req(kind in ("drat","lrat") and mode=="sat-"+kind,"proof format mismatch")
    cnf,proof=u["cnf"],u["proof"]
    req(type(cnf) is str and type(proof) is str and 0<len(cnf)<=120000 and 0<len(proof)<=250000,"SAT proof size limits")
    req(all(c in "\r\n\t" or " "<=c<="~" for c in cnf+proof),"only ASCII text proofs")
    for s in (cnf,proof):
        for line in s.splitlines():
            if line.strip().startswith("c ") or line.strip()=="c":continue
            for tok in line.split():
                if tok in ("p","cnf","a","d"):continue
                req(re.fullmatch(r"-?(?:0|[1-9][0-9]{0,5})",tok) and abs(int(tok))<=200000,"proof token outside bounded integer format")
    source=envdir("XILONXS_ROOT")
    with tempfile.TemporaryDirectory() as d:
        loc=Path(d)
        for k,h in PINS.items():
            dat=verified_bytes(source/k,h,True).decode()
            p=(loc/k).with_suffix(".mts")
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_text(dat.replace("from '../engine/cdclSolver';","from '../engine/cdclSolver.mts';"))
        shutil.copyfile(ROOT/"unified"/"xs_sat_bridge.mjs",loc/"src/core/bridge.mjs")
        try:
            a=read_json(run([os.environ.get("XILON_NODE","node"),str(loc/"src/core/bridge.mjs")],
                             cwd=loc,stdin=can(u),timeout=15).encode().split(b'"elapsedMs"')[0].rstrip(b',')+b'}}') if False else None
            stdout=run([os.environ.get("XILON_NODE","node"),str(loc/"src/core/bridge.mjs")],cwd=loc,stdin=can(u),timeout=15)
        except Missing as ex:
            if "timed out" not in str(ex):raise
            return receipt("xilonxs/"+kind,"APPLIED","A supplied text SAT refutation", "UNRESOLVED",raw,{"detail":"time limit"},LINKS["xilonxs"])
        import json
        a=json.loads(stdout);a["checks"].pop("elapsedMs",None)
        (loc/"formula.cnf").write_text(cnf)
        (loc/("certificate."+kind)).write_text(proof)
        ext=compare_ext(kind,loc)
    accepted=a["checks"]["verified"] is True and a["checks"]["derivedEmptyClause"] is True
    b=ext["status"]
    if (b=="VERIFIED" and not accepted) or (b=="REJECTED" and accepted):status="CHECKERS_DISAGREE"
    elif not accepted:status="REJECTED"
    elif b=="VERIFIED":status="CERTIFIED"
    else:status="VERIFIED_LOCAL"
    return receipt("xilonxs/"+kind,"APPLIED","Text DIMACS and "+kind.upper()+" refutation; no claim without the empty clause",
                 status,raw,{"xilonxs":a,"independent_checker":ext},LINKS["xilonxs"])
