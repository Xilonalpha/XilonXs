"""Adaptive bounded feasibility with independently checked outcomes."""
import copy, solver, checkpoint, exact_certificate

def witness(p,x):
    box=solver.validate(p)
    return isinstance(x,list) and len(x)==len(box) and all(type(v) is int and l<=v<=h for v,(l,h) in zip(x,box)) and all(sum(a*v for a,v in zip(r[:-1],x))<=r[-1] for r in p['rows'])

def rows(p):
    box=solver.validate(p); n=len(box); A=[r[:-1] for r in p['rows']]; b=[r[-1] for r in p['rows']]
    for i,(l,h) in enumerate(box):
        a=[int(i==j) for j in range(n)]; A.extend([a,[-v for v in a]]); b.extend([h,-l])
    return A,b,n

def verify(p,r):
    if r.get('problem_sha256')!=solver.digest(p): return False
    if r['status']=='WITNESS': return witness(p,r['point'])
    if r['status']=='CERTIFIED_INFEASIBLE':
        if r['method']=='cuts': return exact_certificate.verify(*rows(p),r['certificate'])
        if r['method']=='checkpoint': return solver.replay(p,r['certificate'],budget=1000000)['status']=='CERTIFIED'
    return False

def solve(p,budget=1000,state=None):
    box=solver.validate(p)
    if type(budget)!=int or not 1<=budget<=100000: raise ValueError('budget')
    def finish(r,method):
        r.update(method=method,problem_sha256=solver.digest(p))
        if r['status']!='UNRESOLVED' and not verify(p,r): raise ValueError('verification failed')
        return r
    if state is None:
        for x in ([l for l,h in box],[h for l,h in box],[max(l,min(0,h)) for l,h in box]):
            if witness(p,x): return finish({'status':'WITNESS','point':x},'direct')
        if budget>=4 and len(p['rows'])+2*len(box)<=1024:
            r=exact_certificate.solve(*rows(p),budget=budget//2)
            if r['status']=='CERTIFIED_INFEASIBLE': return finish(r,'cuts')
            if r['status']=='WITNESS' and witness(p,r['point']): return finish(r,'cuts')
            budget-=budget//2
    r=checkpoint.advance(p,copy.deepcopy(state),budget)
    if r['status']=='CERTIFIED': r['status']='CERTIFIED_INFEASIBLE'
    return finish(r,'checkpoint')
