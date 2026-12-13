"""Bounded feasibility pipeline with exact certificate replay."""
import solver,checkpoint,unbounded,copy

def solve(p,budget=1000,state=None):
    box=solver.validate(p); n=p['dimension']; A=[r[:-1] for r in p['rows']]; b=[r[-1] for r in p['rows']]
    if state is None:
        for i,(l,h) in enumerate(box):
            a=[0]*n;a[i]=1; A.append(a);b.append(h);A.append([-v for v in a]);b.append(-l)
        if len(A)<=1024:
            r=unbounded.solve(A,b,n)
            if r['status']=='CERTIFIED_INFEASIBLE' and unbounded.verify(A,b,n,r): return {'status':'CERTIFIED_INFEASIBLE','method':'elimination','certificate':r}
            if r['status']=='WITNESS' and unbounded.verify(A,b,n,r): return {'status':'WITNESS','method':'elimination','point':r['point']}
    r=checkpoint.advance(p,copy.deepcopy(state),budget);r['method']='checkpoint';return r
