"""XILONAI MVP 0.2 with unified integration. Original commands remain available."""
import argparse, json, sys
from pathlib import Path
from unified.engines import Missing, perform
from unified.launcher import BASE, MODES, serve
import run_mvp02

def main():
    if len(sys.argv)>1 and sys.argv[1]=="job":
        # Legacy local CLI: job input.json [jobs.sqlite]. Paths never come from web inputs.
        import os
        if not 3<=len(sys.argv)<=4:
            print("Usage: python3 run.py job input.json [jobs.sqlite]",file=sys.stderr);return 2
        args=sys.argv[2:]
        if len(args)==2:os.environ["XILON_JOBS_DB"]=args[1]
        sys.argv[1:]=["verify","save-job",args[0]]
    if len(sys.argv)>1 and sys.argv[1] in ("sparse","diophantine","affine","shifts","shifts-start","shifts-resume","carry","symbolic","symmetry","unbounded","graph-job","save-job"):sys.argv.insert(1,"verify")
    if len(sys.argv)>1 and sys.argv[1] in ("schedule","fir-verify","fir-design","test"):return run_mvp02.main()
    p=argparse.ArgumentParser()
    q=p.add_subparsers(dest="cmd",required=True)
    s=q.add_parser("studio");s.add_argument("--port",type=int,default=8779)
    s=q.add_parser("verify");s.add_argument("engine",choices=MODES);s.add_argument("input",type=Path,nargs="?")
    o=p.parse_args()
    if o.cmd=="studio":
        if not 1024<=o.port<=65535:p.error("port outside range")
        return serve(o.port)
    try:
        path=o.input or (Path(__file__).parent/"examples"/BASE[o.engine] if o.engine in BASE else None)
        if path:
            with path.open('rb') as f:raw=f.read(500001)
            if len(raw)>500000:raise ValueError("input too large")
        else:raw=b""
        print(json.dumps(perform(o.engine,raw),ensure_ascii=False,indent=2))
    except Missing as e:
        print(json.dumps({"status":"ENGINE_UNAVAILABLE","detail":str(e)}));return 2
    except (ValueError,TypeError,KeyError,OSError) as e:
        print(json.dumps({"status":"REJECTED","detail":str(e)[:1500]}));return 2
    return 0
if __name__=="__main__":raise SystemExit(main())
