"""Bidirectional semantic change audit for integer difference constraints."""
from .engines import read_json,req,receipt,can,sha
import schedule

LABEL={
    "UNCHANGED":"Aceleași planuri sunt admise.",
    "TIGHTER":"Versiunea nouă acceptă strict mai puține planuri.",
    "LOOSER":"Versiunea nouă acceptă strict mai multe planuri.",
    "MIXED":"Unele planuri devin admise, altele devin interzise.",
    "AFTER_INFEASIBLE":"Versiunea nouă nu admite niciun plan.",
    "BEFORE_INFEASIBLE":"Versiunea nouă face din nou posibil un plan.",
    "BOTH_INFEASIBLE":"Niciuna dintre versiuni nu admite un plan."
}

def input_projects(z):
    req(type(z) is dict and set(z)=={"before_csv","after_csv"},"expected before_csv and after_csv")
    req(all(type(v) is str and len(v)<=32000 for v in z.values()),"CSV byte budget")
    a,b=(schedule.project(z[k]) for k in ("before_csv","after_csv"))
    names=tuple(sorted(set(a[0])|set(b[0])))
    req(len(names)<=32 and len(a[1])<=80 and len(b[1])<=80,"rule comparison cap: 32 variables and 80 rules per version")
    return (names,a[1]),(names,b[1])

def query(src,target,i):
    # To disprove x-y<=b use y-x<=-b-1, which is its exact integer negation.
    # Internal IDs never collide with user IDs; target's name remains in the receipt.
    name,x,y,b=target
    seq={r[0] for r in src[1]}
    rid=f"__xilon_neg_{i}"
    while rid in seq:rid+="_"
    return (src[0],tuple(sorted(src[1]+((rid,y,x,-b-1),))))

def derive(src,target,cert):
    if cert["kind"]=="conflict":return []
    return [{"rule_id":r[0],"certificate":schedule.solve(query(src,r,i))} for i,r in enumerate(target[1])]

def make(z):
    a,b=input_projects(z)
    p,q=schedule.solve(a),schedule.solve(b)
    evidence={"format":"xilon-rule-diff/1","scope_sha256":sha(can([a,b])),
              "before":p,"after":q,"before_to_after":derive(a,b,p),"after_to_before":derive(b,a,q)}
    summary=check(z,evidence)
    return dict(certificate=evidence,**summary)

def check(z,c):
    a,b=input_projects(z)
    req(type(c) is dict and set(c)=={"format","scope_sha256","before","after","before_to_after","after_to_before"} and c["format"]=="xilon-rule-diff/1","wrong certificate schema")
    req(c["scope_sha256"]==sha(can([a,b])),"rule set binding mismatch")
    x=c["before"];y=c["after"]
    schedule.verify(a,x);schedule.verify(b,y)
    def audit(src,tgt,self_cert,items):
        req(type(items) is list,"check list required")
        if self_cert["kind"]=="conflict":
            req(not items,"an infeasible premise must not carry witness claims")
            return [],0
        req(len(items)==len(tgt[1]),"one check per target constraint required")
        violations=[]
        for i,(r,item) in enumerate(zip(tgt[1],items,strict=True)):
            req(type(item) is dict and set(item)=={"rule_id","certificate"} and item["rule_id"]==r[0],"check order or rule identity mismatch")
            evidence=item["certificate"]
            schedule.verify(query(src,r,i),evidence)
            if evidence["kind"]=="assignment":
                rid,lhs,rhs,bound=r;v=evidence["values"]
                actual=v[lhs]-v[rhs];req(actual>bound,"counterexample did not violate its target")
                violations.append(dict(rule=rid,values=v,actual_gap=actual,allowed_max=bound))
        return violations,len(items)
    old_only,n1=audit(a,b,x,c["before_to_after"]);new_only,n2=audit(b,a,y,c["after_to_before"])
    if x["kind"]=="conflict" and y["kind"]=="conflict":res="BOTH_INFEASIBLE"
    elif y["kind"]=="conflict":res="AFTER_INFEASIBLE"
    elif x["kind"]=="conflict":res="BEFORE_INFEASIBLE"
    elif old_only and new_only:res="MIXED"
    elif old_only:res="TIGHTER"
    elif new_only:res="LOOSER"
    else:res="UNCHANGED"
    a_ids={r[0]:r[1:] for r in a[1]};b_ids={r[0]:r[1:] for r in b[1]}
    return dict(verdict=res,summary=LABEL[res],directional_checks=n1+n2,
                added_rules=sorted(b_ids.keys()-a_ids.keys()),removed_rules=sorted(a_ids.keys()-b_ids.keys()),
                edited_rules=sorted(k for k in a_ids.keys()&b_ids.keys() if a_ids[k]!=b_ids[k]),
                old_only_witnesses=old_only,new_only_witnesses=new_only,
                replay_input=dict(problem=z,certificate=c))

def invoke(mode,raw):
    z=read_json(raw)
    if mode=="rule-diff":
        payload=make(z)
    else:
        req(type(z) is dict and set(z)=={"problem","certificate"},"expected problem and certificate")
        payload=check(z["problem"],z["certificate"])
    return receipt("mvp-0.2/rule-diff","APPLIED","Integer difference constraints only; whole-model two-way implication", "CERTIFIED",raw,payload)
