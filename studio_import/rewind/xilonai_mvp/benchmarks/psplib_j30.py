"""Reproduce the precedence-only PSPLIB benchmark; project resources deliberately omitted."""
import argparse,hashlib,heapq,json,re,sys,time,zipfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from unified.rule_diff import make

def ints(line):
    return list(map(int,line.split())) if re.fullmatch(r"[\d \t]+",line.strip()) else []

def fields(text):
    pre=text.split("PRECEDENCE RELATIONS:")[1].split("REQUESTS/DURATIONS:")[0]
    duration=text.split("REQUESTS/DURATIONS:")[1].split("RESOURCEAVAILABILITIES:")[0]
    ref=[v for l in text.split("PROJECT INFORMATION:")[1].split("PRECEDENCE RELATIONS:")[0].splitlines() if len(v:=ints(l))==6]
    p={}
    for l in pre.splitlines():
        v=ints(l)
        if v:
            a,m,t,*e=v
            if m!=1 or t!=len(e):raise ValueError("unexpected precedence format")
            p[a]=tuple(e)
    d={}
    for l in duration.splitlines():
        v=ints(l)
        if v:
            a,m,k,*_=v
            if m!=1:raise ValueError("non-single-mode")
            d[a]=k
    if len(p)!=32 or set(p)!=set(d) or len(ref)!=1:raise ValueError("unexpected input")
    return p,d,ref[0][-1]

def cpm(succ,d):
    ind={i:0 for i in d};dist={i:0 for i in d};visited=0
    for dest in succ.values():
        for j in dest:ind[j]+=1
    q=[j for j in d if ind[j]==0];heapq.heapify(q)
    while q:
        i=heapq.heappop(q);visited+=1
        for j in succ[i]:
            dist[j]=max(dist[j],dist[i]+d[i]);ind[j]-=1
            if ind[j]==0:heapq.heappush(q,j)
    if visited!=len(d):raise ValueError("project graph contains cycle")
    return dist[max(d)]

def to_csv(succ,d,deadline):
    s="rule,lhs,rhs,max_gap\n"
    s+="".join(f"prev_{i}_{j},v{i},v{j},{-d[i]}\n" for i in sorted(succ) for j in succ[i])
    return s+f"deadline,v{max(d)},v{min(d)},{deadline}\n"

def main(p):
    items=[]
    zhash=hashlib.sha256(p.read_bytes()).hexdigest()
    with zipfile.ZipFile(p) as z:
        manifest=set(z.namelist())
        for j in range(1,5):
            for i in range(1,7):
                name=f"j30{j}_{i}.sm"
                if name not in manifest:raise ValueError(name)
                succ,d,reported=fields(z.read(name).decode("ascii"))
                critical=cpm(succ,d)
                if critical!=reported:raise ValueError("CPM differs from published MPM time")
                rng=[("tight",critical+1,"TIGHTER"),("impossible",critical-1,"AFTER_INFEASIBLE")]
                for case,new,expect in rng:
                    inp=dict(before_csv=to_csv(succ,d,critical+3),after_csv=to_csv(succ,d,new))
                    t=time.perf_counter();r=make(inp);ms=1000*(time.perf_counter()-t)
                    if r["verdict"]!=expect:raise ValueError(name+" "+case)
                    items.append(dict(instance=name,critical=critical,rules=1+sum(map(len,succ.values())),
                                       case=case,after_deadline=new,verdict=r["verdict"],ms=round(ms,3)))
    ms=sorted(x["ms"] for x in items)
    return dict(archive_sha256=zhash,scope="PSPLIB j30 precedence/durations only. Deadlines are inserted for the experiment; resource capacities omitted.",
                tests=len(items),median_engine_ms=round((ms[23]+ms[24])/2,3),max_engine_ms=ms[-1],details=items)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("zip",type=Path)
    p=a.parse_args()
    print(json.dumps(main(p.zip),indent=2))
