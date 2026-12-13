"""Independent exact checker for integer linear infeasibility certificates."""
import json, hashlib
MAX_DIM=64
MAX_ROWS=4096
MAX_BITS=4096

def integer(x):
    if type(x) is not int or x.bit_length()>MAX_BITS: raise ValueError('invalid integer')
    return x

def verify(problem, certificate):
    n=integer(problem['dimension'])
    rows=problem['rows']
    if not 1<=n<=MAX_DIM or not isinstance(rows,list) or not 1<=len(rows)<=MAX_ROWS: raise ValueError('invalid dimensions')
    for row in rows:
        if len(row)!=n+1: raise ValueError('row dimension')
        for x in row: integer(x)
    if certificate.get('kind')!='nonnegative_combination': raise ValueError('unknown certificate')
    weights=certificate['weights']
    if len(weights)!=len(rows): raise ValueError('weight dimension')
    for w in weights:
        if integer(w)<0: raise ValueError('negative multiplier')
    sums=[sum(w*r[i] for w,r in zip(weights,rows)) for i in range(n+1)]
    if any(sums[:-1]) or sums[-1]>=0: raise ValueError('not a contradiction')
    digest=hashlib.sha256(json.dumps(problem,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    return {'status':'CERTIFIED','claim':'infeasible','problem_sha256':digest,'contradiction_rhs':sums[-1]}

def search(problem):
    """Find simple opposite-row contradictions; failure is not a proof."""
    rows=problem['rows']; n=problem['dimension']
    if type(n) is not int or not 1<=n<=MAX_DIM or not 1<=len(rows)<=MAX_ROWS: raise ValueError('invalid dimensions')
    seen={}
    for i,r in enumerate(rows):
        if len(r)!=n+1: raise ValueError('row dimension')
        for x in r: integer(x)
        a=tuple(r[:-1]); b=r[-1]
        if not any(a) and b<0:
            w=[0]*len(rows); w[i]=1; return {'kind':'nonnegative_combination','weights':w}
        other=seen.get(tuple(-x for x in a))
        if other is not None and b+rows[other][-1]<0:
            w=[0]*len(rows); w[i]=w[other]=1; return {'kind':'nonnegative_combination','weights':w}
        if a not in seen or b<rows[seen[a]][-1]: seen[a]=i
    return None
