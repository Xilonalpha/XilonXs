"""Exact bounded Pareto enumeration; certificates cover the remaining domain."""
import copy, optimize, solver

def solve(p,obj,budget=10000):
    optimize.objectives(p,obj)
    if type(budget)!=int or not 1<=budget<=100000: raise ValueError('budget')
    # Partition by the first objective strictly better than each discovered vector.
    todo=[(copy.deepcopy(p),[])]; points=[]; leaves=[]; used=0
    while todo:
        q,path=todo.pop()
        if used>=budget:return {'status':'UNRESOLVED','points':points,'nodes':used}
        r=optimize.solve(q,obj,budget-used);used+=r.get('nodes',0)
        if r['status']=='CERTIFIED':leaves.append([path,r['certificate']]);continue
        if r['status']!='OPTIMAL':return {'status':'UNRESOLVED','points':points,'nodes':used}
        v=r['values']; points.append({'point':r['point'],'values':v,'path':path,'proof':r})
        for i,a in enumerate(obj):
            child=copy.deepcopy(q)
            child['rows'] += [[-z for z in obj[j]]+[-v[j]] for j in range(i)]+[a+[v[i]-1]]
            todo.append((child,path+[i]))
    out={'status':'PARETO_COMPLETE','points':points,'leaves':leaves,'nodes':used}
    verify(p,obj,out);return out

def verify(p,obj,r):
    optimize.objectives(p,obj)
    if r['status']!='PARETO_COMPLETE':raise ValueError('incomplete')
    records={}
    for item in r['points']:
        k=tuple(item['path'])
        if k in records:raise ValueError('duplicate')
        records[k]=('point',item)
    for path,c in r['leaves']:
        k=tuple(path)
        if k in records:raise ValueError('duplicate')
        records[k]=('leaf',c)
    todo=[(copy.deepcopy(p),())]
    while todo:
        q,path=todo.pop()
        if path not in records:raise ValueError('missing branch')
        tag,item=records.pop(path)
        if tag=='leaf':solver.replay(q,item);continue
        optimize.verify(q,obj,item['proof']);v=item['proof']['values']
        if item['values']!=v or item['point']!=item['proof']['point']:raise ValueError('point mismatch')
        for i,a in enumerate(obj):
            child=copy.deepcopy(q);child['rows'] += [[-z for z in obj[j]]+[-v[j]] for j in range(i)]+[a+[v[i]-1]]
            todo.append((child,path+(i,)))
    if records:raise ValueError('extra records')
    if 'frontier' in r and r['frontier']!=frontier(r):raise ValueError('frontier mismatch')
    return True

def frontier(r):
    if r['status']!='PARETO_COMPLETE':raise ValueError('incomplete')
    vs=sorted(set(tuple(x['values']) for x in r['points']))
    return [list(v) for v in vs if not any(w!=v and all(a<=b for a,b in zip(w,v)) for w in vs)]
