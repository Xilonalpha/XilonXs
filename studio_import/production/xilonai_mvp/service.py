"""Shared local JSON API, durable job ledger and certificate replay."""
import json,sqlite3,hashlib,graph,checkpoint,solver
from contextlib import closing

def canonical(x): return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)
def dispatch(req):
    p=req['problem']; op=req['operation']
    if op in ('production','verify-production'):
        import production
        return {'verified':production.verify(p,req['certificate'])} if op.startswith('verify') else production.solve(p,req.get('budget',10000))
    if op in ('transport','verify-transport'):
        import transport
        if op=='verify-transport':return {'verified':transport.verify(p,req['certificate'])}
        return transport.solve(p,req.get('budget',10000))
    if op in ('exact-certificate','verify-exact-certificate'):
        import exact_certificate as e
        args=(p['matrix'],p['rhs'],p['dimension'])
        if op.startswith('verify'):return {'verified':e.verify(*args,req['certificate'])}
        return e.solve(*args,req.get('budget',10000))
    if op in ('pareto','verify-pareto'):
        import pareto
        if op=='verify-pareto':return {'verified':pareto.verify(p['constraints'],p['objectives'],req['certificate'])}
        r=pareto.solve(p['constraints'],p['objectives'],req.get('budget',10000))
        if r['status']=='PARETO_COMPLETE':r['frontier']=pareto.frontier(r)
        return r
    if op in ('optimize','verify-optimize'):
        import optimize
        if op=='verify-optimize':return {'verified':optimize.verify(p['constraints'],p['objectives'],req['certificate'])}
        return optimize.solve(p['constraints'],p['objectives'],req.get('budget',10000))
    if op in ('adaptive','verify-adaptive'):
        import adaptive
        if op=='verify-adaptive': return {'verified':adaptive.verify(p,req['certificate'])}
        return adaptive.solve(p,req.get('budget',1000),req.get('checkpoint'))
    if op=='schedule':
        import schedule
        return schedule.solve(schedule.project(p['csv']))
    if op in ('signed-binary','verify-signed-binary'):
        import signed_binary as sb
        if op.startswith('verify'):return {'verified':sb.verify(p['terms'],req['certificate'])}
        r=sb.runs(p['terms'])
        if not sb.verify(p['terms'],r):raise ValueError('verification failed')
        return r
    if op=='sparse':
        import arithmetic
        return arithmetic.score(p['terms'])
    if op=='carry':
        import carry
        r=carry.normalize(p['terms'])
        if not carry.verify(p['terms'],r):raise ValueError('verification failed')
        return r
    if op=='affine':
        import affine
        return affine.reduce_system(p['matrix'],p['rhs'],p['dimension'])
    if op=='diophantine':
        import diophantine
        return diophantine.solve(p['coefficients'],p['rhs'])
    if op=='symbolic':
        import symbolic
        return symbolic.canonical(p['terms'],p['dimension'])
    if op=='symmetry':
        import symmetry
        return symmetry.orbit(p['terms'],p['dimension'])
    if op=='unbounded':
        import unbounded
        return unbounded.solve(p['matrix'],p['rhs'],p['dimension'])
    if op=='structural':
        import structural
        return structural.compare(p)
    if op=='orchestrate':
        import orchestrator
        return orchestrator.solve(p,req.get('budget',1000),req.get('checkpoint'))
    if op=='combinatorics':
        import combinatorics
        return combinatorics.count(p)
    if op=='verify-combinatorics':
        import combinatorics
        return {'verified':combinatorics.verify(p,req['certificate'])}
    if op=='graph': return graph.solve(p)
    if op=='bounded': return checkpoint.advance(p,req.get('checkpoint'),req.get('budget',1000))
    if op=='verify-graph': return {'verified':graph.verify(p,req['certificate'])}
    if op=='verify-bounded': return solver.replay(p,req['certificate'])
    raise ValueError('unknown operation')
def execute(req,path):
    if req.get('operation')=='parallel':
        import parallel
        return {'result':parallel.run(req['problem']['jobs'],path,req.get('workers',2),req.get('rounds',1))}
    raw=canonical(req); key=hashlib.sha256(raw.encode()).hexdigest(); out=dispatch(json.loads(raw))
    with closing(sqlite3.connect(path)) as db, db:
        db.execute('CREATE TABLE IF NOT EXISTS jobs (id TEXT PRIMARY KEY, request TEXT NOT NULL, result TEXT NOT NULL)')
        db.execute('INSERT OR REPLACE INTO jobs VALUES (?,?,?)',(key,raw,canonical(out)))
    return {'job_id':key,'result':out}
