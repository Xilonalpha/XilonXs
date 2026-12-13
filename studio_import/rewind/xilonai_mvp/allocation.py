"""Integer resource allocation with exact cost and replayable optimum."""

def model(p):
    if type(p) is not dict or set(p)!={'demand','resources'}:raise ValueError('allocation schema')
    d=p['demand']; rs=p['resources']
    if type(d) is not int or not 0<=d<=10**9 or type(rs) is not list or not 1<=len(rs)<=16:raise ValueError('allocation scope')
    names=[]; caps=[]; costs=[]
    for r in rs:
        if type(r) is not dict or set(r)!={'name','capacity','unit_cost_cents'}:raise ValueError('resource schema')
        n,c,v=r['name'],r['capacity'],r['unit_cost_cents']
        if type(n) is not str or not 1<=len(n)<=80 or n in names or any(type(x) is not int or not 0<=x<=10**9 for x in (c,v)):raise ValueError('resource value')
        names.append(n);caps.append(c);costs.append(v)
    k=len(rs);return names,caps,costs,d

def solve(p):
    names,caps,costs,d=model(p)
    if sum(caps)<d:return {'status':'CERTIFIED_INFEASIBLE','capacity':sum(caps),'demand':d}
    x=[0]*len(names); left=d
    for i in sorted(range(len(names)),key=lambda i:(costs[i],i)):
        x[i]=min(left,caps[i]);left-=x[i]
    # Dual lower bound: lambda*d - sum(capacity*max(lambda-cost,0)).
    lam=max((costs[i] for i,v in enumerate(x) if v),default=0)
    out={'status':'OPTIMAL','allocation':dict(zip(names,x)),'cost_cents':sum(a*b for a,b in zip(x,costs)),'dual_price':lam}
    if not verify(p,out):raise RuntimeError('allocation replay failed')
    return out

def verify(p,r):
    names,caps,costs,d=model(p)
    if type(r) is not dict:return False
    if r.get('status')=='CERTIFIED_INFEASIBLE':return sum(caps)<d and r=={'status':'CERTIFIED_INFEASIBLE','capacity':sum(caps),'demand':d}
    if r.get('status')!='OPTIMAL' or set(r)!={'status','allocation','cost_cents','dual_price'}:return False
    a=r['allocation']; lam=r['dual_price']; cost=r['cost_cents']
    if type(a) is not dict or set(a)!=set(names) or type(lam) is not int or not 0<=lam<=10**9 or type(cost) is not int:return False
    x=[a[n] for n in names]
    return all(type(v) is int and 0<=v<=c for v,c in zip(x,caps)) and sum(x)==d and cost==sum(v*c for v,c in zip(x,costs))==lam*d-sum(c*max(lam-v,0) for c,v in zip(caps,costs))
