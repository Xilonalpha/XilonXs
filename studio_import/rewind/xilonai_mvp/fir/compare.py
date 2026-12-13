"""Compare against identical-scope direct rounding and center DC correction."""
import json
from fractions import Fraction
from pathlib import Path
from verify_global import check

raw=Path("reference.json").read_bytes()
s=json.loads(raw); outcomes=check(raw,json.loads(Path("global-certificate.json").read_bytes()))
Q=1<<s["bits"]
better=zeros=0
for f in s["filters"]:
    h=f["taps"]
    def baseline(b):
        step=Q>>b
        c=[round(Fraction(x,step)) for x in h]
        c[len(c)//2]+=(1<<b)-sum(c)
        d=[a*step-x for a,x in zip(c,h)]
        return Fraction((s["hi"]-s["lo"])*sum(x for x in d if x>0),Q)
    ours=next(b for b,e,w in outcomes[f["id"]] if e<=8)
    base=next(b for b in range(8,19) if baseline(b)<=8)
    if base>ours:better+=1
    if base<ours: print("baseline uses wider candidate space and wins", f["id"])
    print(f"{f['id']}: ours={ours}, baseline={base}; at our width: ours={float(dict((b,e) for b,e,w in outcomes[f['id']])[ours]):.5f}, baseline={float(baseline(ours)):.5f}")
print(f"{better}/{len(s['filters'])} filters gain fractional width versus center-corrected rounding at threshold 8.")
