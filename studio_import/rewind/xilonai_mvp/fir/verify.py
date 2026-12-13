"""Verifier independent of design.py. No floating-point arithmetic."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

def need(ok):
    if not ok:
        raise ValueError("certificate mismatch")

def integer_list(x,n):
    need(type(x) is list and len(x)==n and all(type(v) is int for v in x))

def lower_bound(ref,scale,target):
    # Every pair increased by one contributes +2 to the DC total.
    # After the center choice, take the required number of cheapest pairs.
    base=[]; prices=[]
    for x in ref[:len(ref)//2]:
        floor,res=divmod(x,scale)
        base.append((floor,res))
        if res:
            prices.append(2*(scale-2*res))
    prices.sort()
    center,res=divmod(ref[len(ref)//2],scale)
    total=2*sum(a for a,r in base)+center
    floor_cost=2*sum(r for a,r in base)+res
    costs=[]
    for bit in range(1+bool(res)):
        slack=target-total-bit
        if slack>=0 and slack%2==0 and slack//2<=len(prices):
            costs.append(floor_cost+bit*(scale-2*res)+sum(prices[:slack//2]))
    need(bool(costs))
    return min(costs)

def check(spec_raw,cert):
    s=json.loads(spec_raw); q=s["bits"]; lo,hi=s["lo"],s["hi"]
    need(s.get("format")=="xilon-fir-fixture-1" and type(q) is int and 18<=q<=62)
    need(type(lo) is int and type(hi) is int and lo<0<hi)
    need(cert.get("format")=="xilon-fir-certificate-1" and cert["spec_sha256"]==hashlib.sha256(spec_raw).hexdigest())
    need(cert["widths"]==list(range(8,19)))
    fs=s["filters"]; entries=cert["entries"]
    need(len(fs)==len(entries)>0 and len({f["id"] for f in fs})==len(fs))
    outcomes={}
    for f,e in zip(fs,entries,strict=True):
        ref=f["taps"]; n=len(ref); integer_list(ref,n)
        need(n>=3 and n%2==1 and ref==ref[::-1] and sum(ref)==1<<q and f["id"]==e["id"])
        need([r["bits"] for r in e["candidates"]]==cert["widths"])
        outcomes[f["id"]]=[]
        for r in e["candidates"]:
            b=r["bits"]; k=r["coefficients"]; step=1<<(q-b)
            integer_list(k,n)
            need(k==k[::-1] and sum(k)==1<<b)
            for x,a in zip(ref,k):
                need(x//step <= a <= -((-x)//step))
            d=[a*step-x for x,a in zip(ref,k)]
            l1=sum(map(abs,d))
            need(type(r["l1"]) is int and r["l1"]==l1==lower_bound(ref,step,1<<b))
            # Direct analytical oracle in this DC-preserving model: sum(d)=0.
            p=sum(x for x in d if x>0)
            a=(hi-lo)*p
            integer_list(r["errors"],2)
            need(r["errors"]==[-a,a])
            w=r["worst_input"]; integer_list(w,n)
            need(all(lo<=x<=hi for x in w) and sum(x*y for x,y in zip(w,d))==a)
            pos=sum(x for x in k if x>0)
            neg=sum(x for x in k if x<0)
            lower,upper=lo*pos+hi*neg,hi*pos+lo*neg
            integer_list(r["accumulator"],2)
            need(r["accumulator"]==[lower,upper] and type(r["acc_bits"]) is int)
            width=r["acc_bits"]; cap=1<<(width-1)
            need(-cap<=lower<=upper<cap and (width==1 or lower< -cap//2 or upper>=cap//2))
            outcomes[f["id"]].append((b,Fraction(a,1<<q),width))
    return outcomes

if __name__=="__main__":
    outcomes=check(Path("reference.json").read_bytes(),json.loads(Path("certificate.json").read_bytes()))
    print(f"OK: {sum(map(len,outcomes.values()))} certified designs for {len(outcomes)} filters.")
    for name,xs in outcomes.items():
        a=next((it for it in xs if it[1]<=8),None)
        if a:
            b,e,w=a
            print(f"{name}: first <=8 codes: {b} fractional bits; exact error {e} ({float(e):.5f}); accumulator {w} bits")
