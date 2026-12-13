"""Producer: exact dynamic programming for DC-preserving integer coefficients."""
import hashlib
import json
from pathlib import Path

def choices(h,scale):
    a=h//scale
    return (a,) if h % scale == 0 else (a,a+1)

def solve(ref,bits,qbits):
    step=1<<(qbits-bits)
    m=len(ref)//2
    table={0:(0,())}
    for i, h in enumerate(ref[:m+1]):
        mult = 1 if i==m else 2
        nxt={}
        for dc,(loss,path) in table.items():
            for a in choices(h,step):
                s=dc+mult*a
                item=(loss+mult*abs(a*step-h),path+(a,))
                if s not in nxt or item<nxt[s]:
                    nxt[s]=item
        table=nxt
    if 1<<bits not in table:
        raise ValueError("no unity-DC solution")
    cost,path=table[1<<bits]
    return cost,list(path+path[-2::-1])

def endpoints(coeff,lo,hi):
    return sum(min(d*lo,d*hi) for d in coeff),sum(max(d*lo,d*hi) for d in coeff)

def case(ref,bits,qbits,lo,hi):
    cost,k=solve(ref,bits,qbits)
    delta=[a*(1<<(qbits-bits))-b for a,b in zip(k,ref)]
    v0,v1=endpoints(delta,lo,hi)
    u0,u1=endpoints(k,lo,hi)
    width=max(1,(-u0-1).bit_length()+1,u1.bit_length()+1)
    return dict(bits=bits,coefficients=k,l1=cost,errors=[v0,v1],accumulator=[u0,u1],acc_bits=width,
                worst_input=[hi if d>0 else lo for d in delta])

def main():
    raw=Path("reference.json").read_bytes()
    spec=json.loads(raw)
    q=spec["bits"]
    entries=[]
    for f in spec["filters"]:
        entries.append(dict(id=f["id"],candidates=[case(f["taps"],b,q,spec["lo"],spec["hi"]) for b in range(8,19)]))
    Path("certificate.json").write_text(json.dumps(dict(format="xilon-fir-certificate-1",spec_sha256=hashlib.sha256(raw).hexdigest(),
                                                      widths=list(range(8,19)),entries=entries),separators=(",",":"))+"\n")

if __name__=="__main__":
    main()
