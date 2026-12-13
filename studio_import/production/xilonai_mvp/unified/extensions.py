"""Bridges the extins/affine branches without overwriting Studio's entry point."""
from collections import Counter
import heapq
from pathlib import Path
import tempfile,shutil,sys
import arithmetic,affine,diophantine
from .engines import read_json,req,Missing,receipt,can,envdir,run,verified_bytes,integer_polyhedron,LINKS,ROOT

def sparse_direct(terms):
    # Independent sparse signed carry calculation: carry by floor division and
    # keep track of the discarded (nonnegative) remainder without expansion.
    masses=Counter()
    for e,c in terms:masses[e]+=c
    ordered=sorted(masses)
    carry=0; lower=False
    for i,e in enumerate(ordered):
        carry+=masses[e]
        if i+1<len(ordered):
            d=ordered[i+1]-e
            if carry==0:continue
            if d>=abs(carry).bit_length()+1:
                lower=True;carry= -1 if carry<0 else 0
            else:
                q=carry>>d
                lower=lower or carry!=(q<<d)
                carry=q
    sign= -1 if carry<0 else 1 if carry>0 or lower else 0
    weight=None
    if all(c>=0 for e,c in terms):
        pq=list(masses);heapq.heapify(pq);weight=0
        while pq:
            e=heapq.heappop(pq);v=masses.pop(e)
            weight+=v&1
            if v>=2:
                if e+1 not in masses:heapq.heappush(pq,e+1)
                masses[e+1]+=v//2
    return dict(sign=sign,weight=weight)

def primary(mode,raw):
    z=read_json(raw)
    req(type(z) is dict,"expected JSON object")
    if mode=="sparse":
        req(set(z)=={"terms"} and type(z["terms"]) is list and 1<=len(z["terms"])<=4096,"expected terms")
        t=z["terms"]
        req(all(type(p) is list and len(p)==2 and all(type(x) is int for x in p) for p in t),"expected [exponent, coefficient]")
        r=arithmetic.score(t);v=sparse_direct(t)
        req(r==v,"sparse checkers disagree")
        return receipt("mvp-0.2/sparse-dyadic","APPLIED","Exact sign; Hamming weight only for nonnegative coefficients", "CERTIFIED",raw,
                       {"result":r,"independent_sparse_replay":True})
    if mode=="diophantine":
        req(set(z)=={"coefficients","rhs"} and type(z["coefficients"]) is list,"expected coefficients and rhs")
        a,b=z["coefficients"],z["rhs"];p=diophantine.solve(a,b)
        req(diophantine.verify(a,b,p),"Bézout verification failed")
        return receipt("mvp-0.2/bezout","APPLIED","A single integer linear equality","CERTIFIED",raw,
                       {"claim":"feasible" if p["kind"]=="point" else "infeasible","certificate":p})
    req(mode=="affine" and set(z)=={"matrix","rhs","dimension"},"expected affine matrix, rhs and dimension")
    A,b,n=z["matrix"],z["rhs"],z["dimension"]
    req(type(n) is int and 1<=n<=24 and type(A) is list and type(b) is list and 1<=len(A)==len(b)<=80 and all(type(row) is list for row in A),"affine bounds")
    try:
        p=affine.reduce_system(A,b,n)
    except OverflowError:
        return receipt("mvp-0.2/affine-lattice","APPLIED","Integer equalities","UNRESOLVED",raw,{"detail":"resource limit"})
    req(affine.verify(A,b,n,p),"affine replay failed")
    claim="feasible" if p["kind"]=="point" else "infeasible"
    cross=None
    if n<=8 and len(A)<=40 and all(abs(x)<=10**9 for row in A for x in row) and all(abs(x)<=10**9 for x in b):
        both=[row+[r] for row,r in zip(A,b)]+[[-x for x in row]+[-r] for row,r in zip(A,b)]
        try:
            q=integer_polyhedron(can({"dimension":n,"rows":both}))
        except Missing:
            q=None
        if q and q["status"]=="CERTIFIED":
            cross=q["evidence"];req(cross["claim"]==claim,"affine and inequality engines disagree")
    return receipt("mvp-0.2/affine-lattice","APPLIED","Integer equalities; lattice basis via deterministic replay, feasibility cross-checked when available",
          "CERTIFIED" if cross or claim=="feasible" else "REPLAYED",raw,
          {"claim":claim,"certificate":p,"basis_verification":"deterministic replay, not an independent proof of basis completeness",
           "independent_feasibility_check":cross})

S_PINS={
 "xilon_proof_engine/linear.py":"590f4fc8cb4e8ddf504dd9c3a8dbc7bc4b5c5b42",
 "xilon_fraction_state/separation.py":"262590c601c12a681a6fac86e0631a5277d64e7e",
 "xilon_sorted_rises/xilon_checkpoint_core.py":"86d05560069d8f93df8909a9aded9be70feb27cf"
}
def symbolic(mode,raw):
    z=read_json(raw)
    req(type(z) is dict,"expected symbolic JSON object")
    u=envdir("XILONAIMATE_ROOT")
    with tempfile.TemporaryDirectory() as loc:
        p=Path(loc)
        for f,d in S_PINS.items():
            dest=p/"sources"/f
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(verified_bytes(u/f,d,True))
        for f in ("cells.py","resume.py","worker.py"):
            shutil.copyfile(ROOT/"unified"/"symbolic"/f,p/f)
        try:
            out=run([sys.executable,"-E",str(p/"worker.py"),str(p/"sources"),mode],cwd=p,stdin=can(z),timeout=30)
        except Missing:
            return receipt("xilonaimate/symbolic-shifts","APPLIED","Affine exponents of positive terms","UNRESOLVED",raw,source=LINKS["native"])
    result=read_json(out.encode())
    status=result.pop("status")
    return receipt("xilonaimate/symbolic-shifts","APPLIED","Affine exponents of positive terms; exact binary weight set",status,raw,result,LINKS["native"])
