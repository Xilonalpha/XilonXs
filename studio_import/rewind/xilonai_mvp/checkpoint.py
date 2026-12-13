"""Resumable bounded search; every saved leaf and split is replayed."""
import solver

def advance(p,state=None,budget=1000):
    box=solver.validate(p)
    if type(budget)!=int or not 1<=budget<=100000: raise ValueError('budget')
    if state is None: state={'problem_sha256':solver.digest(p),'tree':['pending']}
    if state['problem_sha256']!=solver.digest(p): raise ValueError('scope')
    stack=[(box,state['tree'])]; pending=[]; seen=0
    while stack:
        b,t=stack.pop(); seen+=1
        if seen>1000000: raise ValueError('checkpoint size')
        if t==['pending']: pending.append((b,t))
        elif isinstance(t,list) and len(t)==2 and t[0]=='row':
            i=t[1]
            if type(i)!=int or not 0<=i<len(p['rows']) or solver.minimum(p['rows'][i],b)<=p['rows'][i][-1]: raise ValueError('invalid leaf')
        elif isinstance(t,list) and len(t)==5 and t[0]=='split':
            _,i,k,l,r=t
            if type(i)!=int or not 0<=i<len(b) or type(k)!=int or not b[i][0]<=k<b[i][1]: raise ValueError('invalid split')
            a,c=solver.split(b,i,k); stack.extend([(c,r),(a,l)])
        else: raise ValueError('invalid checkpoint')
    used=0
    while pending and used<budget:
        b,t=pending.pop(); used+=1
        for i,r in enumerate(p['rows']):
            if solver.minimum(r,b)>r[-1]: t[:]=['row',i]; break
        else:
            i=max(range(len(b)),key=lambda i:b[i][1]-b[i][0]); l,h=b[i]
            if l==h: return {'status':'WITNESS','point':[l for l,h in b]}
            k=(l+h)//2; L=['pending']; R=['pending']; t[:]=['split',i,k,L,R]; a,c=solver.split(b,i,k); pending.extend([(c,R),(a,L)])
    if pending: return {'status':'UNRESOLVED','checkpoint':state,'pending':len(pending)}
    solver.replay(p,state,budget=1000000); return {'status':'CERTIFIED','certificate':state}
