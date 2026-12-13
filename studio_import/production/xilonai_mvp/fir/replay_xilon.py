"""Replay exact maximum proofs using the original xilonaimate linear kernel."""
import argparse
import importlib.util
import json
from pathlib import Path
from verify_global import check

def rows_for(d,lo,hi,maximum):
    n=len(d); rows=[]; weights=[]
    for i,c in enumerate(d):
        if not c:continue
        row=[0]*n
        row[i]=1 if c>0 else -1
        weights.append([len(rows),abs(c)])
        rows.append((row,hi if c>0 else -lo))
    weights.append([len(rows),1])
    rows.append(([-c for c in d],-maximum-1))
    return rows,["conic",weights]

def main(root):
    spec_path=Path("reference.json")
    raw=spec_path.read_bytes()
    cert=json.loads(Path("global-certificate.json").read_bytes())
    check(raw,cert)
    spec=json.loads(raw)
    p=root/"xilon_proof_engine"/"linear.py"
    desc=importlib.util.spec_from_file_location("xilon_linear",p)
    m=importlib.util.module_from_spec(desc)
    desc.loader.exec_module(m)
    count=0
    for f,e in zip(spec["filters"],cert["entries"],strict=True):
        h=f["taps"]
        for r in e["candidates"]:
            step=1<<(spec["bits"]-r["bits"])
            d=[a*step-x for x,a in zip(h,r["coefficients"])]
            for sign in (-1,1):
                rows, proof=rows_for([sign*x for x in d],spec["lo"],spec["hi"],r["errors"][1])
                if m.replay(rows,len(h),proof) is not None:
                    raise RuntimeError("expected exact contradiction")
                rows[-1]=(rows[-1][0],rows[-1][1]+1)
                try:m.replay(rows,len(h),proof)
                except ValueError:pass
                else:raise RuntimeError("invalid proof accepted")
                count+=1
    print(f"XILON kernel: {count} exact error-bound proofs accepted; {count} mutated bounds rejected.")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("xilonaimate_checkout",type=Path)
    main(parser.parse_args().xilonaimate_checkout)
