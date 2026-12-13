"""Small applied models compiled to the existing XILON exact integer optimizer."""
import hashlib
import optimize
import solver
from .engines import can, read_json, receipt

DOMAINS = {"cover", "assign", "budget"}
LIMIT = 20000

def require(rule, error):
    if not rule:
        raise ValueError(error)

def shape(obj, *fields):
    require(type(obj) is dict and set(obj) == set(fields), "Câmpuri așteptate: "+", ".join(fields))

def integer(x):
    require(type(x) is int and 0 <= x <= 10**9, "Valoare întreagă necesară (0–1 miliard)")
    return x

def sequence(xs, maximum):
    require(type(xs) is list and 1 <= len(xs) <= maximum, f"Lista trebuie să aibă 1–{maximum} elemente")
    return xs

def names(xs, maximum):
    sequence(xs, maximum)
    require(all(type(x) is str and 0 < len(x) <= 80 and x.strip()==x for x in xs), "Identificator invalid")
    require(len(set(xs)) == len(xs), "Identificatori dublați")
    return xs

def compile_model(domain, p):
    require(domain in DOMAINS, "Domeniu necunoscut")
    if domain == "cover":
        shape(p, "required", "options")
        needed = names(p["required"], 64)
        items = sequence(p["options"], 24)
        for x in items: shape(x, "id", "cost", "covers")
        labels = names([x["id"] for x in items], 24)
        covered = [set(names(x["covers"], 64)) for x in items]
        require(all(c <= set(needed) for c in covered), "Cerință necunoscută în acoperire")
        cost = [integer(x["cost"]) for x in items]
        rows = [[-int(k in c) for c in covered]+[-1] for k in needed]
        obj = [cost, [1]*len(labels)]
    elif domain == "assign":
        shape(p, "resources", "tasks", "costs")
        resources, tasks = names(p["resources"], 24), names(p["tasks"], 24)
        n, m = len(resources), len(tasks)
        require(n*m<=24, "Maximum 24 de perechi resursă–sarcină")
        scores = p["costs"]
        require(type(scores) is list and len(scores)==n and all(type(x) is list and len(x)==m for x in scores), "Dimensiune matrice invalidă")
        labels = [(a,b) for a in resources for b in tasks]
        cells = [x for row in scores for x in row]
        rows = [[int(i//m==j) for i in range(n*m)]+[1] for j in range(n)]
        for j in range(m):
            a = [int(i%m==j) for i in range(n*m)]
            rows.extend([a+[1],[-v for v in a]+[-1]])
        obj = [[0 if x is None else integer(x) for x in cells]]
    else:
        shape(p, "budget", "options")
        limit = integer(p["budget"])
        items = sequence(p["options"],24)
        for x in items: shape(x,"id","cost","points")
        labels = names([x["id"] for x in items],24)
        cost = [integer(x["cost"]) for x in items]
        obj = [[-integer(x["points"]) for x in items], cost]
        rows = [cost+[limit]]
    dims = len(labels)
    bounds = [[0, 0 if domain=="assign" and cells[i] is None else 1] for i in range(dims)]
    return {"dimension":dims,"rows":rows,"box":bounds},obj,labels

def digest(domain, p):
    return hashlib.sha256(can({"domain":domain,"input":p})).hexdigest()

def verify(domain, p, cert):
    model, obj, _ = compile_model(domain,p)
    shape(cert, "scope_sha256", "math")
    require(cert["scope_sha256"] == digest(domain,p), "Certificatul nu corespunde datelor")
    r = cert["math"]
    require(type(r) is dict, "Certificat invalid")
    if r.get("status") == "OPTIMAL":
        shape(r,"status","point","values","proofs")
        require(type(r["point"]) is list and type(r["values"]) is list and all(type(v) is int for v in r["values"]) and type(r["proofs"]) is list,"Structură de optim invalidă")
        if not optimize.verify(model,obj,r):
            raise ValueError("Verificarea optimului a eșuat")
        return "OPTIMAL"
    shape(r,"status","certificate")
    require(r["status"]=="CERTIFIED","Nu există decizie de verificat")
    solver.replay(model,r["certificate"])
    return "CERTIFIED_INFEASIBLE"

def solve(domain,p):
    model,obj,labels = compile_model(domain,p)
    math = optimize.solve(model,obj,budget=LIMIT)
    nodes = math.get("nodes")
    status = math["status"]
    if status not in {"CERTIFIED","OPTIMAL"}:
        return "UNRESOLVED", {"summary":"Limita de căutare a fost atinsă. Niciun optim demonstrat."}
    cert = {"scope_sha256":digest(domain,p),"math":{k:v for k,v in math.items() if k!="nodes"}}
    payload = {"domain":domain,"input":p,"certificate":cert}
    if len(can(payload)) > 450000:
        return "UNRESOLVED", {"summary":"Dovada depășește limita de export. Niciun certificat emis."}
    verdict = verify(domain,p,cert)
    evidence = {"replay_input":payload,"nodes":nodes}
    if verdict=="CERTIFIED_INFEASIBLE":
        return verdict,{"summary":"Nu există soluție care să respecte toate condițiile.",**evidence}
    selected = [k for k,x in zip(labels,math["point"]) if x]
    if domain=="assign":
        evidence["assignments"]=[dict(resource=a,task=b) for a,b in selected]
        evidence["cost"]=math["values"][0]
        msg="Alocare cu cost minim: "+str(evidence["cost"])
    elif domain=="cover":
        evidence.update(selected=selected,cost=math["values"][0],count=math["values"][1])
        msg=f"Acoperire completă: {len(selected)} opțiuni, cost minim {evidence['cost']}"
    else:
        evidence.update(selected=selected,points=-math["values"][0],cost=math["values"][1])
        msg=f"Scor maxim {evidence['points']}, cu cost minim {evidence['cost']}"
    return verdict,{"summary":msg,**evidence}

def invoke(mode,raw):
    p = read_json(raw)
    if mode=="domain-replay":
        shape(p,"domain","input","certificate")
        require(type(p["domain"]) is str,"Domeniu invalid")
        verdict = verify(p["domain"],p["input"],p["certificate"])
        return receipt("studio/domain-replay","APPLIED","Recompilare deterministă a modelului; verificare fără căutare.","CERTIFIED",raw,{"summary":"Certificat verificat independent de căutare.","verdict":verdict})
    domain=mode.removeprefix("domain-")
    status,evidence=solve(domain,p)
    return receipt("studio/domain-"+domain,"APPLIED","Model discret finit; optimul se referă strict la datele și obiectivele introduse.",status,raw,evidence)
