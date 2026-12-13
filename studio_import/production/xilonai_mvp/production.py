"""Single-product multi-period procurement/production with exact transport replay.
Unlimited storage, no backorders, integer quantities and nonnegative cent costs.
"""
import transport

def model(p):
    if type(p) is not dict or set(p)!={'capacity','unit_cost','demand','holding_cost'}: raise ValueError('production schema')
    cap,c,d,h=(p[k] for k in ('capacity','unit_cost','demand','holding_cost'))
    if type(d) is not list or not 1<=len(d)<=16: raise ValueError('periods')
    n=len(d)
    if any(type(a) is not list or len(a)!=n for a in (cap,c)) or type(h) is not list or len(h)!=n-1: raise ValueError('dimensions')
    if any(type(v) is not int or not 0<=v<=10**7 for v in cap+c+d+h): raise ValueError('values')
    return dict(supply=cap,demand=d,cost=[[None if j<i else c[i]+sum(h[i:j]) for j in range(n)] for i in range(n)])

def plan(p,t,r):
    n=len(p['demand']); f=r['flow']; production=f[:n]; inventory=[]; stock=0
    for x,y in zip(production,p['demand']):
        stock+=x-y; inventory.append(stock)
    return {'production':production,'inventory':inventory,'cost_cents':r['cost_cents']}

def solve(p,budget=10000):
    t=model(p); r=transport.solve(t,budget); out={'status':r['status'],'certificate':r}
    if r['status']=='OPTIMAL':out.update(plan(p,t,r))
    return out

def verify(p,r):
    t=model(p)
    if type(r) is not dict or type(r.get('certificate')) is not dict:return False
    c=r['certificate']
    if r.get('status')!=c.get('status') or not transport.verify(t,c):return False
    if r['status']=='OPTIMAL':
        expected=plan(p,t,c)
        return all(type(r.get(k)) is type(v) and r[k]==v for k,v in expected.items()) and all(type(x) is int for k in ('production','inventory') for x in r[k])
    return r['status']=='CERTIFIED_INFEASIBLE'
