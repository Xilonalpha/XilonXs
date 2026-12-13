"""Exact bounded lexicographic optimization with independently replayable bounds."""
import solver, checkpoint, copy

def objectives(p, obj):
    box=solver.validate(p)
    if not isinstance(obj,list) or not 1<=len(obj)<=16: raise ValueError('objectives')
    for a in obj:
        if len(a)!=len(box): raise ValueError('objective dimension')
        for v in a: solver.integer(v)
    return box

def value(a,x): return sum(u*v for u,v in zip(a,x))

def solve(p,obj,budget=10000):
    box=objectives(p,obj)
    if type(budget)!=int or not 1<=budget<=100000: raise ValueError('budget')
    q=copy.deepcopy(p); best=None; cert=[]; used=0
    def query(q):
        nonlocal used
        if used>=budget:return {'status':'UNRESOLVED'}
        r=solver.solve(q,budget-used);used+=r['nodes'];return r
    r=query(q)
    if r['status']!='WITNESS':return r
    best=r['point']
    for a in obj:
        lo=solver.minimum(a,box); hi=value(a,best)
        while lo<hi:
            mid=(lo+hi)//2; trial=copy.deepcopy(q);trial['rows'].append(a+[mid]);r=query(trial)
            if r['status']=='WITNESS':best=r['point'];hi=value(a,best)
            elif r['status']=='CERTIFIED':lo=mid+1
            else:return {'status':'UNRESOLVED','point':best,'nodes':used}
        trial=copy.deepcopy(q);trial['rows'].append(a+[hi-1]);r=query(trial)
        if r['status']!='CERTIFIED':return {'status':'UNRESOLVED','point':best,'nodes':used}
        cert.append(r['certificate']);q['rows'] += [a+[hi],[-v for v in a]+[-hi]]
    out={'status':'OPTIMAL','point':best,'values':[value(a,best) for a in obj],'proofs':cert,'nodes':used}
    verify(p,obj,out);return out

def verify(p,obj,r):
    box=objectives(p,obj);x=r['point']
    if r['status']!='OPTIMAL' or len(x)!=len(box) or any(type(v)!=int or not l<=v<=h for v,(l,h) in zip(x,box)):raise ValueError('point')
    if any(value(a[:-1],x)>a[-1] for a in p['rows']):raise ValueError('infeasible point')
    if r['values']!=[value(a,x) for a in obj] or len(r['proofs'])!=len(obj):raise ValueError('objectives')
    q=copy.deepcopy(p)
    for a,v,c in zip(obj,r['values'],r['proofs']):
        trial=copy.deepcopy(q);trial['rows'].append(a+[v-1]);solver.replay(trial,c)
        q['rows'] += [a+[v],[-u for u in a]+[-v]]
    return True
