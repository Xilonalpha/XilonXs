"""Bounded process pool; parent alone writes the persistent ledger."""
from concurrent.futures import ProcessPoolExecutor
from contextlib import closing
import hashlib,json,sqlite3,service,multiprocessing

def _work(raw,rounds):
    req=json.loads(raw); records=[]
    for _ in range(rounds):
        raw=service.canonical(req)
        out=service.dispatch(req)
        records.append((hashlib.sha256(raw.encode()).hexdigest(),raw,service.canonical(out)))
        if req['operation'] not in ('adaptive','bounded','orchestrate') or not isinstance(out,dict) or out.get('status')!='UNRESOLVED' or 'checkpoint' not in out:break
        req['checkpoint']=out['checkpoint']
    return records

def run(jobs,db,workers=2,rounds=1):
    if type(jobs)!=list or not 1<=len(jobs)<=64 or type(workers)!=int or not 1<=workers<=4 or type(rounds)!=int or not 1<=rounds<=20:raise ValueError('parallel limits')
    raw=[]
    for job in jobs:
        if type(job)!=dict or job.get('operation') in ('batch','parallel') or 'problem' not in job:raise ValueError('invalid job')
        s=service.canonical(job)
        if len(s)>262144:raise ValueError('job size')
        raw.append(s)
    with ProcessPoolExecutor(max_workers=workers,mp_context=multiprocessing.get_context("spawn")) as pool:
        groups=list(pool.map(_work,raw,[rounds]*len(raw)))
    with closing(sqlite3.connect(db)) as conn,conn:
        conn.execute('CREATE TABLE IF NOT EXISTS jobs (id TEXT PRIMARY KEY, request TEXT NOT NULL, result TEXT NOT NULL)')
        conn.executemany('INSERT OR REPLACE INTO jobs VALUES (?,?,?)',[r for group in groups for r in group])
    return [{'job_id':g[-1][0],'result':json.loads(g[-1][2])} for g in groups]
