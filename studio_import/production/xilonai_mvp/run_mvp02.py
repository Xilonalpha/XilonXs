"""Unified entry point for XILONAI MVP 0.2 integration."""
import argparse, subprocess, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def main():
    p=argparse.ArgumentParser(); p.add_argument('module',choices=['schedule','fir-verify','fir-design','test']); p.add_argument('args',nargs=argparse.REMAINDER); a=p.parse_args()
    if a.module=='schedule': return subprocess.call([sys.executable,str(ROOT/'schedule.py'),*a.args])
    if a.module=='test':
        for cwd in (ROOT,ROOT/'fir'):
            rc=subprocess.call([sys.executable,'-m','unittest','discover','-v'],cwd=cwd)
            if rc:return rc
        return 0
    return subprocess.call([sys.executable,'verify_global.py' if a.module=='fir-verify' else 'global_design.py',*a.args],cwd=ROOT/'fir')
if __name__=='__main__':raise SystemExit(main())
