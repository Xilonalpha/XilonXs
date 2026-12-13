"""CSV difference-constraint checker with portable exact evidence. No dependencies."""
import argparse, csv, hashlib, io, json, re, sys
from pathlib import Path
import kernel

VER = 'xilon-schedule/1'
COL = ['rule', 'lhs', 'rhs', 'max_gap']
NAME = re.compile(r'[A-Za-z0-9_.-]{1,48}\Z')
INT = re.compile(r'-?[0-9]{1,10}\Z')
MAX_BYTES = 500_000
MAX_GAP = 10**9

def require(test, msg):
    if not test:
        raise ValueError(msg)

def text(path):
    with open(path, 'rb') as f:
        b = f.read(MAX_BYTES+1)
    require(len(b) <= MAX_BYTES, 'file exceeds the byte limit')
    return b.decode('utf-8-sig')

def project(body):
    reader = csv.reader(io.StringIO(body, newline=''), strict=True)
    require(next(reader, None) == COL, 'expected CSV header: '+','.join(COL))
    ids, rules, variables = set(), [], set()
    for i, row in enumerate(reader, 2):
        require(len(rules) < kernel.MAX_ROWS, 'too many rules')
        require(len(row)==4, f'line {i}: expected four fields')
        rid, lhs, rhs, n = row
        require(all(NAME.fullmatch(k) for k in (rid,lhs,rhs)), f'line {i}: invalid identifier')
        require(INT.fullmatch(n) and abs(int(n)) <= MAX_GAP, f'line {i}: invalid gap')
        require(rid not in ids, f'line {i}: duplicate rule {rid}')
        ids.add(rid);variables.update((lhs,rhs));rules.append((rid,lhs,rhs,int(n)))
        require(len(variables) <= kernel.MAX_DIM, 'too many variables')
    require(rules, 'no rules')
    return tuple(sorted(variables)),tuple(sorted(rules))

def digest(data):
    return hashlib.sha256(json.dumps([VER,data], ensure_ascii=True,separators=(',',':')).encode()).hexdigest()

def encode(data):
    xs,rules=data
    I={x:i for i,x in enumerate(xs)}
    rows=[]
    for _,lhs,rhs,b in rules:
        row=[0]*len(xs)+[b]
        row[I[lhs]]+=1; row[I[rhs]]-=1
        rows.append(row)
    return dict(dimension=len(xs),rows=rows)

def verify(data,doc):
    require(type(doc) is dict and doc.get('schema')==VER and doc.get('input_sha256')==digest(data),
            'wrong schema or evidence for a different CSV')
    xs,rules=data
    kind=doc.get('kind')
    if kind=='conflict':
        require(set(doc)=={'schema','input_sha256','kind','rule_ids'},'unexpected certificate fields')
        ids=doc.get('rule_ids')
        require(type(ids) is list and 0<len(ids)<=len(xs) and all(type(i) is str for i in ids),'invalid conflict rule list')
        stated=set(ids)
        require(len(ids)==len(stated) and stated <= {r[0] for r in rules},'duplicate or unknown conflict rule')
        cert=dict(kind='nonnegative_combination',weights=[int(r[0] in stated) for r in rules])
        return kernel.verify(encode(data),cert)
    require(kind=='assignment' and set(doc)=={'schema','input_sha256','kind','values'},'unknown evidence type or fields')
    v=doc.get('values')
    require(type(v) is dict and set(v)==set(xs), 'assignment does not cover exactly the variables')
    require(all(type(x) is int and abs(x)<=kernel.MAX_DIM*MAX_GAP for x in v.values()),'assignment must contain bounded integers')
    require(all(v[lhs]-v[rhs]<=bound for _,lhs,rhs,bound in rules),'assignment violates a rule')
    return {'status':'CERTIFIED','claim':'feasible'}

def solve(data):
    xs,rules=data
    v={x:0 for x in xs}
    prev={}
    changed=None
    for _ in xs:
        changed=None
        for rid,u,p,b in rules:
            if v[u]>v[p]+b:
                v[u]=v[p]+b
                prev[u]=(p,rid)
                changed=u
        if changed is None:break
    doc=dict(schema=VER,input_sha256=digest(data))
    if changed is None:
        m=min(v.values())
        doc.update(kind='assignment',values={k:w-m for k,w in v.items()})
    else:
        z=changed
        for _ in xs:z=prev[z][0]
        seq=[];p=z
        while True:
            p,rid=prev[p];seq.append(rid)
            if p==z:break
            if len(seq)>=len(xs):raise RuntimeError('invalid predecessor cycle')
        doc.update(kind='conflict',rule_ids=sorted(seq))
    verify(data,doc)
    return doc

def read_document(file):
    def pairs(vs):
        d={}
        for k,v in vs:
            require(k not in d, 'duplicate evidence key')
            d[k]=v
        return d
    def parse_int(s):
        require(len(s)<=16,'oversized evidence integer')
        return int(s)
    def bad(s):raise ValueError('only integers allowed in evidence')
    return json.loads(text(file),object_pairs_hook=pairs,parse_int=parse_int,parse_float=bad,parse_constant=bad)

def explain(data,doc):
    info=verify(data,doc)
    if doc['kind']=='assignment':
        return 'FEASIBLE: '+', '.join(f'{k}={v}' for k,v in doc['values'].items())
    ids=set(doc['rule_ids'])
    rows=[f'  {k}: {x} - {y} <= {b}' for k,x,y,b in data[1] if k in ids]
    return 'INFEASIBLE: adding these rules gives 0 <= '+str(info['contradiction_rhs'])+'\n'+'\n'.join(rows)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest='operation',required=True)
    cmd=sub.add_parser('check');cmd.add_argument('csv');cmd.add_argument('--out',required=True)
    cmd=sub.add_parser('verify');cmd.add_argument('csv');cmd.add_argument('certificate')
    opt=parser.parse_args()
    try:
        data=project(text(opt.csv))
        if opt.operation=='check':
            doc=solve(data)
            with open(opt.out,'x',encoding='utf-8') as f:
                json.dump(doc,f,indent=2);f.write('\n')
        else:doc=read_document(opt.certificate)
        print(explain(data,doc))
    except (ValueError,OSError,csv.Error,RecursionError) as exc:
        print(f'ERROR: {exc}',file=sys.stderr);return 2
    return 0
if __name__=='__main__':raise SystemExit(main())
