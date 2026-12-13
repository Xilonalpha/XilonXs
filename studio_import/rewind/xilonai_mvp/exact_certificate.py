"""Integer cutting-plane certificates: nonnegative combinations and gcd floors."""
from math import gcd
from affine import validate

def verify(A,b,n,cert):
    validate(A,b,n)
    rows=list(zip(map(tuple,A),b))
    if not isinstance(cert,list) or len(cert)>100000:return False
    try:
        for step in cert:
            if type(step) is not list:return False
            if len(step)==2 and step[0]=='floor':
                i=step[1]
                if type(i) is not int or not 0<=i<len(rows):return False
                a,v=rows[i];d=gcd(*a) or 1; rows.append((tuple(x//d for x in a),v//d))
            elif len(step)==5 and step[0]=='add':
                _,i,j,u,v=step
                if any(type(x) is not int for x in (i,j,u,v)) or not(0<=i<len(rows) and 0<=j<len(rows) and u>0 and v>0):return False
                if max(u.bit_length(),v.bit_length())>16384:return False
                a,c=rows[i]; z,w=rows[j];rows.append((tuple(u*x+v*y for x,y in zip(a,z)),u*c+v*w))
            else:return False
            if any(x.bit_length()>16384 for x in (*rows[-1][0],rows[-1][1])):return False
        return any(not any(a) and v<0 for a,v in rows)
    except (TypeError,ValueError,IndexError):return False

def solve(A,b,n,budget=10000):
    validate(A,b,n)
    if type(budget) is not int or not 1<=budget<=100000:raise ValueError('budget')
    rows=list(zip(map(tuple,A),b)); active=list(range(len(rows))); proof=[]
    def add(step,row):
        if len(proof)>=budget or any(x.bit_length()>16384 for x in (*row[0],row[1])):raise OverflowError
        proof.append(step);rows.append(row);return len(rows)-1
    try:
        for j in range(n+1):
            best={}
            for i in active:
                a,v=rows[i];d=gcd(*a) or 1
                if d>1:i=add(['floor',i],(tuple(x//d for x in a),v//d))
                a,v=rows[i]
                if not any(a) and v<0:return {'status':'CERTIFIED_INFEASIBLE','certificate':proof}
                if a not in best or v<rows[best[a]][1]:best[a]=i
            active=list(best.values())
            if j==n:break
            low=[i for i in active if rows[i][0][j]<0];high=[i for i in active if rows[i][0][j]>0];active=[i for i in active if not rows[i][0][j]]
            for i in low:
                for k in high:
                    a,c=rows[i];z,w=rows[k];u,v=z[j],-a[j]
                    active.append(add(['add',i,k,u,v],(tuple(u*x+v*y for x,y in zip(a,z)),u*c+v*w)))
    except OverflowError:return {'status':'UNRESOLVED','reason':'resource budget'}
    if all(v>=0 for v in b):return {'status':'WITNESS','point':[0]*n}
    return {'status':'UNRESOLVED'}
