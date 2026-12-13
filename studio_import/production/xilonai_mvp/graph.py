"""Exact shortest paths with independently checkable optimality labels."""
import heapq

def validate(p):
    n=p['n']; s=p['source']; edges=p['edges']
    if type(n)!=int or not 1<=n<=10000 or type(s)!=int or not 0<=s<n or len(edges)>100000: raise ValueError('graph scope')
    for u,v,w in edges:
        if any(type(x)!=int for x in (u,v,w)) or not (0<=u<n and 0<=v<n and 0<=w<=10**18): raise ValueError('edge')
    return n,s,edges

def solve(p):
    n,s,edges=validate(p); adj=[[] for _ in range(n)]
    for i,(u,v,w) in enumerate(edges): adj[u].append((v,w,i))
    d=[None]*n; parent=[None]*n; d[s]=0; q=[(0,s)]
    while q:
        a,u=heapq.heappop(q)
        if a!=d[u]: continue
        for v,w,i in adj[u]:
            b=a+w
            if d[v] is None or b<d[v]: d[v]=b; parent[v]=i; heapq.heappush(q,(b,v))
    out={'distance':d,'parent':parent}; verify(p,out); return out

def verify(p,c):
    n,s,edges=validate(p); d=c['distance']; par=c['parent']
    if len(d)!=n or len(par)!=n or d[s]!=0 or par[s] is not None: raise ValueError('labels')
    for v in range(n):
        if d[v] is None:
            if par[v] is not None: raise ValueError('unreachable parent')
            continue
        if type(d[v])!=int or d[v]<0: raise ValueError('distance')
        if v==s: continue
        i=par[v]
        if type(i)!=int or not 0<=i<len(edges): raise ValueError('parent')
        u,z,w=edges[i]
        if z!=v or d[u] is None or d[u]+w!=d[v]: raise ValueError('path equality')
    for u,v,w in edges:
        if d[u] is not None and (d[v] is None or d[v]>d[u]+w): raise ValueError('edge inequality')
    done={s}
    for v in range(n):
        if d[v] is None: continue
        path=set()
        while v not in done:
            if v in path: raise ValueError('parent cycle')
            path.add(v); v=edges[par[v]][0]
        done.update(path)
    return True
