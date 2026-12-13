"""Global optimum over all symmetric integer coefficients with unity DC."""
import json
from hashlib import sha256
from pathlib import Path
from design import endpoints

def optimize(h,step,target):
    # Multiplicity two for each symmetric pair forces an even center.
    n=len(h)//2
    D=step*2
    transformed=[2*x for x in h[:n]]+[h[n]]
    floor=[a//D for a in transformed]
    remainder=[a%D for a in transformed]
    demand=target//2-sum(floor)
    order=sorted(range(len(floor)),key=lambda i:(-remainder[i],i))
    if not 0<=demand<=len(floor):
        raise ValueError("invalid DC demand")
    slope=(D-2*remainder[order[demand-1]]) if demand else -D
    for i in order[:demand]:floor[i]+=1
    k=floor[:-1]+[2*floor[-1]]+floor[-2::-1]
    return k,slope

def main():
    raw=Path("reference.json").read_bytes()
    spec=json.loads(raw); q=spec["bits"]; L,U=spec["lo"],spec["hi"]
    out=dict(format="xilon-fir-global-1",spec_sha256=sha256(raw).hexdigest(),entries=[])
    for f in spec["filters"]:
        h=f["taps"]; candidates=[]
        for b in range(8,19):
            step=1<<(q-b); k,slope=optimize(h,step,1<<b)
            d=[a*step-x for x,a in zip(h,k)]
            err=list(endpoints(d,L,U)); low,high=endpoints(k,L,U)
            width=max((-low-1).bit_length(),high.bit_length())+1
            candidates.append(dict(bits=b,coefficients=k,errors=err,accumulator=[low,high],acc_bits=width,
                                   slope=slope,witness=[U if x>0 else L for x in d]))
        out["entries"].append(dict(id=f["id"],candidates=candidates))
    Path("global-certificate.json").write_text(json.dumps(out,separators=(",",":"))+"\n")

if __name__=="__main__":
    main()
