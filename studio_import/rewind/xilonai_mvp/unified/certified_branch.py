"""Orbits, functional graphs, and explicit cutting-plane traces."""
from itertools import permutations
import allagan_orbits,combinatorics,exact_certificate,structural,solver,checkpoint
from .engines import req

def poly_inputs(p):
    req(set(p)=={"matrix","rhs","dimension"},"expected matrix, rhs, dimension")
    A,b,n=p["matrix"],p["rhs"],p["dimension"]
    req(type(n) is int and 1<=n<=12 and type(A) is list and type(b) is list and 1<=len(A)==len(b)<=80 and all(type(r) is list and len(r)==n for r in A),"certificate matrix budget")
    req(all(type(x) is int and abs(x)<=10**12 for r in A for x in r) and all(type(x) is int and abs(x)<=10**12 for x in b),"row coefficient budget")
    return A,b,n

def verify_witness(p,x):
    req(type(x) is list and len(x)==p["dimension"] and all(type(y) is int and l<=y<=h for y,(l,h) in zip(x,p["box"])),"witness out of bounds")
    req(all(sum(a*y for a,y in zip(row,x))<=row[-1] for row in p["rows"]),"witness violates constraints")

def orchestrate(z,p):
    box=solver.validate(p);n=p["dimension"]; A=[r[:-1] for r in p["rows"]];b=[r[-1] for r in p["rows"]]
    state=z.get("checkpoint");budget=z.get("budget",1000)
    req(type(budget) is int and 1<=budget<=2500,"job step budget is 1–2500")
    if state is None and n<=12 and len(A)+2*n<=80:
        for i,(l,h) in enumerate(box):
            a=[int(j==i) for j in range(n)]
            A.extend([a,[-x for x in a]]);b.extend([h,-l])
        p2=dict(matrix=A,rhs=b,dimension=n)
        r=exact_certificate.solve(A,b,n,2500)
        if r["status"]=="CERTIFIED_INFEASIBLE":
            req(exact_certificate.verify(A,b,n,r["certificate"]),"cutting-plane evidence invalid")
            return "CERTIFIED",dict(result=r,method="explicit_integer_rows",proof_problem=p2)
        if r["status"]=="WITNESS":
            verify_witness(p,r["point"])
            return "WITNESS",dict(result=r,method="explicit_integer_rows")
    r=checkpoint.advance(p,state,budget);status=r["status"]
    if status=="WITNESS":verify_witness(p,r["point"])
    e=dict(result=r,method="bounded_checkpoint")
    if status=="UNRESOLVED":e["resume_input"]=dict(operation="orchestrate",problem=p,checkpoint=r["checkpoint"],budget=budget)
    return status,e

def process(op,z,p):
    if op in ("exact-certificate","verify-exact-certificate"):
        A,b,n=poly_inputs(p)
        if op.startswith("verify-"):
            proof=z.get("certificate")
            req(type(proof) is list and len(proof)<=3000,"certificate size")
            ok=exact_certificate.verify(A,b,n,proof)
            return ("CERTIFIED" if ok else "REJECTED"),dict(verified=ok)
        budget=z.get("budget",2500)
        req(type(budget) is int and 1<=budget<=3000,"certificate budget")
        o=exact_certificate.solve(A,b,n,budget);s=o["status"]
        if s=="CERTIFIED_INFEASIBLE":
            req(exact_certificate.verify(A,b,n,o["certificate"]),"generated cutting-plane certificate did not replay")
            s="CERTIFIED"
        elif s=="WITNESS":
            req(all(sum(v*x for v,x in zip(a,o["point"]))<=r for a,r in zip(A,b)),"invalid witness")
        return s,dict(result=o)
    if op=="structural":
        out=structural.compare(p);x,y=p["left"],p["right"];n=len(x)
        check=(len(y)==n and n<=7)
        if check:
            equivalent=any(all(pi[x[i]]==y[pi[i]] for i in range(n)) for pi in permutations(range(n)))
            req(equivalent==out["equivalent"],"structural algorithms disagree")
        return ("CERTIFIED" if check else "COMPUTED"),dict(result=out,independent_small_orbit_check=check,scope="functional digraphs only")
    if op in ("combinatorics","verify-combinatorics"):
        a=combinatorics.count(p)
        if op.startswith("verify-") and a!=z["certificate"]:return "REJECTED",dict(verified=False)
        n,q,k=p["dimension"],p.get("alphabet",2),p["kind"];cross=None
        if k=="parallel" and 2<=n<=6:cross=allagan_orbits.parallel_bruteforce(n)
        if k=="wreath-types" and n<=5 and q<=4:cross=allagan_orbits.conjugacy_type_count(n,q)
        req(cross is None or cross==a["count"],"combinatorics checkers disagree")
        return ("CERTIFIED" if cross is not None else "REPLAYED"),dict(result=a,independent_small_check=cross,
             scope="parallel classes or group conjugacy types, not complete Allagan completion count")
    return orchestrate(z,p)
