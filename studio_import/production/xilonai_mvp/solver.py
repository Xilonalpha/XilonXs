"""Bounded integer search with independently replayable exhaustive splits."""
from kernel import verify, integer, MAX_DIM, MAX_ROWS
import hashlib,json

def validate(p):
    n=integer(p['dimension']); rows=p['rows']; box=p['box']
    if not 1<=n<=MAX_DIM or not isinstance(rows,list) or not 1<=len(rows)<=MAX_ROWS or len(box)!=n: raise ValueError('scope')
    for r in rows:
        if len(r)!=n+1: raise ValueError('row dimension')
        for x in r: integer(x)
    for l,h in box:
        if integer(l)>integer(h): raise ValueError('box')
    return tuple(map(tuple,box))

def minimum(r,b): return sum(a*(l if a>=0 else h) for a,(l,h) in zip(r,b))
def split(b,i,t):
    l,h=b[i]; return b[:i]+((l,t),)+b[i+1:], b[:i]+((t+1,h),)+b[i+1:]
def digest(p): return hashlib.sha256(json.dumps(p,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def solve(p,budget=10000):
    b=validate(p)
    if type(budget) is not int or not 1<=budget<=100000: raise ValueError('budget')
    root=[]; stack=[(b,root)]; used=0
    while stack:
        if used>=budget: return {'status':'UNRESOLVED','nodes':used}
        b,out=stack.pop(); used+=1
        for i,r in enumerate(p['rows']):
            if minimum(r,b)>r[-1]: out.extend(['row',i]); break
        else:
            i=max(range(len(b)),key=lambda i:b[i][1]-b[i][0]); l,h=b[i]
            if l==h: return {'status':'WITNESS','point':[l for l,h in b],'nodes':used}
            t=(l+h)//2; L=[]; R=[]; out.extend(['split',i,t,L,R]); a,c=split(b,i,t); stack.extend([(c,R),(a,L)])
    return {'status':'CERTIFIED','certificate':{'problem_sha256':digest(p),'tree':root},'nodes':used}
def replay(p,c,budget=100000):
    b=validate(p)
    if c['problem_sha256']!=digest(p): raise ValueError('scope hash')
    stack=[(b,c['tree'])]; used=0
    while stack:
        used+=1
        if used>budget: raise ValueError('replay budget')
        b,t=stack.pop()
        if not isinstance(t,list) or not t: raise ValueError('node')
        if t[0]=='row' and len(t)==2:
            i=t[1]
            if type(i) is not int or not 0<=i<len(p['rows']) or minimum(p['rows'][i],b)<=p['rows'][i][-1]: raise ValueError('row proof')
        elif t[0]=='split' and len(t)==5:
            _,i,k,L,R=t
            if type(i) is not int or not 0<=i<len(b) or type(k) is not int or not b[i][0]<=k<b[i][1]: raise ValueError('split')
            a,c=split(b,i,k); stack.extend([(a,L),(c,R)])
        else: raise ValueError('unknown node')
    return {'status':'CERTIFIED','nodes':used}
