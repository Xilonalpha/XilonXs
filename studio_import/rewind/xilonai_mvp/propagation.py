"""Exact integer row propagation; each cut is independently replayable."""
from solver import minimum, validate, digest, split

def cut(row, box, i):
    a=row[i]
    if not a:return box[i]
    rest=sum(c*(l if c>=0 else h) for j,(c,(l,h)) in enumerate(zip(row,box)) if j!=i)
    rhs=row[-1]-rest
    l,h=box[i]
    return (l,min(h,rhs//a)) if a>0 else (max(l,-((-rhs)//a)),h)

def solve(p,budget=10000):
    b=validate(p)
    if type(budget) is not int or not 1<=budget<=100000:raise ValueError('budget')
    root=[]; stack=[(b,root)]; used=0
    while stack:
        if used>=budget:return {'status':'UNRESOLVED','nodes':used}
        b,out=stack.pop();used+=1
        for j,r in enumerate(p['rows']):
            if minimum(r,b)>r[-1]:out.extend(['row',j]);break
        else:
            changed=False
            for j,r in enumerate(p['rows']):
                for i in range(len(b)):
                    v=cut(r,b,i)
                    if v!=b[i]:
                        child=[];out.extend(['cut',j,i,child]);stack.append((b[:i]+(v,)+b[i+1:],child));changed=True;break
                if changed:break
            if changed:continue
            i=max(range(len(b)),key=lambda i:b[i][1]-b[i][0]);l,h=b[i]
            if l==h:return {'status':'WITNESS','point':[l for l,h in b],'nodes':used}
            t=(l+h)//2;L=[];R=[];out.extend(['split',i,t,L,R]);a,c=split(b,i,t);stack.extend([(c,R),(a,L)])
    return {'status':'CERTIFIED','nodes':used,'certificate':{'problem_sha256':digest(p),'tree':root}}

def replay(p,c,budget=100000):
    b=validate(p)
    if type(budget) is not int or not 1<=budget<=100000:raise ValueError('budget')
    if c['problem_sha256']!=digest(p):raise ValueError('hash')
    stack=[(b,c['tree'])];used=0
    while stack:
        used+=1
        if used>budget:raise ValueError('budget')
        b,t=stack.pop()
        if not isinstance(t,list) or not t:raise ValueError('node')
        if t[0]=='row' and len(t)==2:
            j=t[1]
            if type(j) is not int or not 0<=j<len(p['rows']) or minimum(p['rows'][j],b)<=p['rows'][j][-1]:raise ValueError('row')
        elif t[0]=='cut' and len(t)==4:
            _,j,i,child=t
            if type(j) is not int or not 0<=j<len(p['rows']) or type(i) is not int or not 0<=i<len(b):raise ValueError('index')
            # Recompute bound independently using signed coefficient and exact division.
            r=p['rows'][j];a=r[i];l,h=b[i]
            if not a:raise ValueError('zero coefficient')
            residual=r[-1]-sum(min(k*x,k*y) for z,(k,(x,y)) in enumerate(zip(r,b)) if z!=i)
            if a>0:v=(l,min(h,residual//a))
            else:v=(max(l,-(residual//(-a))),h)
            if v==b[i] or v[0]>v[1]:raise ValueError('invalid cut')
            stack.append((b[:i]+(v,)+b[i+1:],child))
        elif t[0]=='split' and len(t)==5:
            _,i,k,L,R=t
            if type(i) is not int or not 0<=i<len(b) or type(k) is not int or not b[i][0]<=k<b[i][1]:raise ValueError('split')
            a,d=split(b,i,k);stack.extend([(a,L),(d,R)])
        else:raise ValueError('node')
    return {'status':'CERTIFIED','nodes':used}
