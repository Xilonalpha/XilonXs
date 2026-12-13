"""No reliance on construction method: verify a discrete supporting slope."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
if __package__:
    from .verify import need,integer_list
else:
    from verify import need,integer_list

def check(raw,cert):
    s=json.loads(raw); q=s["bits"]; L,U=s["lo"],s["hi"]
    need(type(q) is int and 18<=q<=62 and type(L) is int and type(U) is int and L<0<U)
    need(s["format"]=="xilon-fir-fixture-1" and cert["format"]=="xilon-fir-global-1")
    need(cert["spec_sha256"]==sha256(raw).hexdigest())
    need(len(s["filters"])==len(cert["entries"])>0)
    need(len(set(f["id"] for f in s["filters"]))==len(s["filters"]))
    result={}
    for f,e in zip(s["filters"],cert["entries"],strict=True):
        h=f["taps"]; m=len(h)//2
        integer_list(h,len(h))
        need(f["id"]==e["id"] and m>=1 and len(h)%2==1 and h==h[::-1] and sum(h)==1<<q)
        result[f["id"]]=[]
        need([r["bits"] for r in e["candidates"]]==list(range(8,19)))
        for r in e["candidates"]:
            b=r["bits"]; t=r["slope"]; k=r["coefficients"]; step=1<<(q-b); D=2*step
            integer_list(k,len(h))
            need(type(t) is int and -D<=t<=D and k==k[::-1] and sum(k)==1<<b and k[m]%2==0)
            for i in range(m+1):
                if i<m: a=k[i]; H=2*h[i]
                else: a=k[i]//2; H=h[i]
                def phi(z):return abs(D*z-H)
                need(phi(a)-phi(a-1)<=t<=phi(a+1)-phi(a))
            # Convexity yields phi(z)>=phi(a)+t(z-a) on all integers.
            # Sum cancels the slope term for any other unity-DC vector.
            d=[step*x-y for x,y in zip(k,h)]
            worst=(U-L)*sum(x for x in d if x>0)
            integer_list(r["errors"],2); need(r["errors"]==[-worst,worst])
            w=r["witness"]; integer_list(w,len(h))
            need(all(L<=v<=U for v in w) and sum(x*y for x,y in zip(w,d))==worst)
            pos=sum(max(0,x) for x in k); neg=sum(min(0,x) for x in k)
            low,high=pos*L+neg*U,pos*U+neg*L
            integer_list(r["accumulator"],2); need(r["accumulator"]==[low,high])
            width=r["acc_bits"]; need(type(width) is int and 2<=width<=128)
            cap=1<<(width-1)
            need(-cap<=low<=high<cap and (low<-(cap//2) or high>=cap//2))
            result[f["id"]].append((b,Fraction(worst,1<<q),width))
    return result

if __name__=="__main__":
    res=check(Path("reference.json").read_bytes(),json.loads(Path("global-certificate.json").read_bytes()))
    print(f"OK: {sum(map(len,res.values()))} global optima over integer symmetric unity-DC coefficients.")
    for name,xs in res.items():
        b,e,w=next(it for it in xs if it[1]<=8)
        print(f"{name}: {b} fractional bits; exact worst error {e} ({float(e):.5f} codes); {w} accumulator bits")
