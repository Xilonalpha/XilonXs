"""Persistent bounded job queue, explicit resume for adaptive jobs."""
import service, sqlite3, json

def run(jobs,db,rounds=1):
    if type(jobs)!=list or not 1<=len(jobs)<=64 or type(rounds)!=int or not 1<=rounds<=20:raise ValueError('batch limits')
    out=[]
    for job in jobs:
        if job.get('operation')=='batch':raise ValueError('nested batch')
        req=json.loads(service.canonical(job))
        for _ in range(rounds):
            result=service.execute(req,db);r=result['result']
            if req['operation'] not in ('adaptive','bounded','orchestrate') or not isinstance(r,dict) or r.get('status')!='UNRESOLVED' or 'checkpoint' not in r:break
            req['checkpoint']=r['checkpoint']
        out.append(result)
    return out
