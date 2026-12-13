"""Exact capacitated transportation, with residual dual or cut certificates."""
def model(p):
    if type(p) is not dict or set(p)!={'supply','demand','cost'}: raise ValueError('transport schema')
    s,d,c=p['supply'],p['demand'],p['cost']
    if type(s) is not list or type(d) is not list or not 1<=len(s)<=16 or not 1<=len(d)<=16: raise ValueError('transport dimensions')
    if any(type(x) is not int or not 0<=x<=10**9 for x in s+d): raise ValueError('quantity')
    if type(c) is not list or len(c)!=len(s) or any(type(r) is not list or len(r)!=len(d) for r in c): raise ValueError('cost dimensions')
    if any(x is not None and (type(x) is not int or not 0<=x<=10**9) for r in c for x in r): raise ValueError('cost')
    n=len(s)+len(d)+2; t=n-1; edges=[]
    for i,v in enumerate(s): edges.append((0,i+1,v,0))
    for i,r in enumerate(c):
        for j,v in enumerate(r):
            if v is not None: edges.append((i+1,1+len(s)+j,min(s[i],d[j]),v))
    for j,v in enumerate(d): edges.append((1+len(s)+j,t,v,0))
    return n,edges,sum(d)
def residual(e,f):
    for k,((u,v,b,c),x) in enumerate(zip(e,f)):
        if x<b: yield u,v,b-x,c,k,1
        if x>0: yield v,u,x,-c,k,-1
def distances(n,r,source=None):
    d=[0]*n if source is None else [None]*n; pred=[None]*n
    if source is not None:d[source]=0
    for _ in range(n-1):
        changed=False
        for a in r:
            u,v,_,c,_,_=a
            if d[u] is not None and (d[v] is None or d[v]>d[u]+c):d[v]=d[u]+c;pred[v]=a;changed=True
        if not changed:break
    return d,pred
def verify(p,r):
    n,e,target=model(p)
    if type(r) is not dict:return False
    if r.get('status')=='CERTIFIED_INFEASIBLE':
        cut=r.get('cut');
        if type(cut) is not list or any(type(i) is not int or not 0<=i<n for i in cut) or 0 not in cut or n-1 in cut:return False
        return sum(b for u,v,b,c in e if u in cut and v not in cut)<target
    if r.get('status')!='OPTIMAL':return False
    f,h=r.get('flow'),r.get('potential')
    if type(f) is not list or len(f)!=len(e) or type(h) is not list or len(h)!=n or any(type(x) is not int or abs(x)>10**12 for x in h):return False
    bal=[0]*n;cost=0
    for (u,v,b,c),x in zip(e,f):
        if type(x) is not int or not 0<=x<=b:return False
        bal[u]-=x;bal[v]+=x;cost+=c*x
    return bal==[-target]+[0]*(n-2)+[target] and type(r.get('cost_cents')) is int and r['cost_cents']==cost and all(c+h[u]-h[v]>=0 for u,v,b,c,k,z in residual(e,f))
def solve(p,budget=10000):
    n,e,target=model(p)
    if type(budget) is not int or not 1<=budget<=10000:raise ValueError('budget')
    f=[0]*len(e); sent=0
    for _ in range(budget):
        if sent==target:break
        r=list(residual(e,f));d,pred=distances(n,r,0)
        if d[-1] is None:
            out={'status':'CERTIFIED_INFEASIBLE','cut':[i for i,x in enumerate(d) if x is not None]};break
        path=[];v=n-1
        while v:
            a=pred[v];path.append(a);v=a[0]
            if len(path)>=n:raise RuntimeError('invalid residual path')
        delta=min([target-sent]+[a[2] for a in path]);sent+=delta
        for u,v,b,c,k,z in path:f[k]+=z*delta
    else:
        if sent!=target:return {'status':'UNRESOLVED','sent':sent}
    if sent==target:
        h,_=distances(n,list(residual(e,f)))
        out={'status':'OPTIMAL','flow':f,'potential':h,'cost_cents':sum(x*a[3] for x,a in zip(f,e))}
    if not verify(p,out):raise RuntimeError('transport replay failed')
    return out
