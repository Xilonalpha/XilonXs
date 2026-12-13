"""Studio bridge for the Signed branch; raw results retain their own status."""
from .engines import read_json,req,receipt,ROOT
import service,os
from pathlib import Path
OPS={'adaptive','verify-adaptive','optimize','verify-optimize','pareto','verify-pareto','signed-binary','verify-signed-binary'}
def invoke(mode,raw):
    z=read_json(raw)
    req(type(z) is dict and z.get('operation') in OPS|{'batch','parallel'},'unsupported merged operation')
    op=z['operation']; req(type(z.get('problem')) is dict,'problem required')
    if op in {'batch','parallel'}:
        jobs=z['problem'].get('jobs');req(type(jobs) is list and 1<=len(jobs)<=64,'job count')
        req(all(type(j) is dict and j.get('operation') in OPS|{'graph','bounded','orchestrate'} for j in jobs),'unsupported nested job')
        path=Path(os.environ.get('XILON_JOBS_DB',str(ROOT/'jobs.sqlite')))
        if op=='batch':
            import batch
            out=batch.run(jobs,path,z.get('rounds',1))
        else:out=service.execute(z,path)['result']
    else:
        req(type(z.get('budget',1000)) is int and 1<=z.get('budget',1000)<=10000,'budget')
        out=service.dispatch(z)
    return receipt('mvp-0.2/'+op,'APPLIED','Merged engine; inspect individual result and certificate','COMPUTED',raw,{'result':out})
