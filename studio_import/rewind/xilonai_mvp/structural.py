"""Canonical functional digraphs: rooted in-trees attached to directed cycles.
Adapted from the functional-graph equivalence in the Allagan completion report.
"""
from collections import deque

def canonical(f):
    if type(f) is not list or not 1<=len(f)<=512 or any(type(v) is not int or not 0<=v<len(f) for v in f): raise ValueError('functional graph')
    n=len(f); deg=[0]*n; children=[[] for _ in f]
    for v in f: deg[v]+=1
    q=deque(i for i,d in enumerate(deg) if not d); code=['']*n
    while q:
        u=q.popleft(); code[u]='('+''.join(sorted(children[u]))+')'; v=f[u]; children[v].append(code[u]); deg[v]-=1
        if not deg[v]: q.append(v)
    seen=set(); components=[]
    for u in range(n):
        if not deg[u] or u in seen: continue
        cycle=[]; v=u
        while v not in seen:
            seen.add(v); cycle.append('('+''.join(sorted(children[v]))+')'); v=f[v]
        components.append(min(tuple(cycle[i:]+cycle[:i]) for i in range(len(cycle))))
    return sorted(components)

def compare(p):
    a,b=canonical(p['left']),canonical(p['right']); return {'equivalent':a==b,'left':[list(x) for x in a],'right':[list(x) for x in b]}
