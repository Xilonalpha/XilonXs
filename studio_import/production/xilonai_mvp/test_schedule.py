import random, unittest, tempfile
from pathlib import Path
from schedule import project,solve,verify,read_document,MAX_BYTES,text

HEADER='rule,lhs,rhs,max_gap\n'
BAD=HEADER+'cap,c,a,10\nreview,b,c,-4\nproduction,a,b,-8\n'
class Tests(unittest.TestCase):
    def test_conflict(self):
        p=project(BAD);d=solve(p)
        self.assertEqual(verify(p,d)['contradiction_rhs'],-2)
        d['rule_ids'].pop()
        with self.assertRaises(ValueError):verify(p,d)
    def test_binding_and_order(self):
        p=project(BAD);d=solve(p)
        self.assertEqual(verify(project(HEADER+'\n'.join(reversed(BAD.splitlines()[1:]))+'\n'),d)['claim'],'infeasible')
        with self.assertRaises(ValueError):verify(project(BAD.replace('10','12')),d)
    def test_feasible_witness(self):
        p=project(BAD.replace('10','12'));d=solve(p)
        self.assertEqual(d['values'],{'a':0,'b':8,'c':12})
        d['values']['c']=13
        with self.assertRaises(ValueError):verify(p,d)
    def test_self_loop(self):
        p=project(HEADER+'r,x,x,-1\n')
        self.assertEqual(solve(p)['rule_ids'],['r'])
    def test_invalid_csv(self):
        for row in ['a,x,y,0\na,x,y,1', 'a,x,y,1000000001', 'a,x,y,1.2','a,x,1','a,x,y,True','a,x,y,1,2']:
            with self.subTest(row=row),self.assertRaises(ValueError):project(HEADER+row)
    def test_bad_json(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'e.json'
            for bad in ['{"schema":1,"schema":2}','{"n":1.0}','{"n":99999999999999999999}', '{"n":NaN}']:
                p.write_text(bad)
                with self.assertRaises(ValueError):read_document(p)
            p.write_bytes(b'0'*(MAX_BYTES+1))
            with self.assertRaises(ValueError):text(p)
    def test_500_against_floyd_warshall(self):
        rnd=random.Random(277)
        for t in range(500):
            n=rnd.randrange(1,8)
            rows=[(rnd.randrange(n),rnd.randrange(n),rnd.randrange(-5,9)) for _ in range(rnd.randrange(1,28))]
            d=[[0 if a==b else 10**12 for b in range(n)] for a in range(n)]
            for a,b,w in rows:d[b][a]=min(d[b][a],w)
            for k in range(n):
                for i in range(n):
                    for j in range(n):d[i][j]=min(d[i][j],d[i][k]+d[k][j])
            p=project(HEADER+''.join(f'{i},x{a},x{b},{w}\n' for i,(a,b,w) in enumerate(rows)))
            w=solve(p); v=verify(p,w)
            self.assertEqual(v['claim']=='infeasible',any(d[i][i]<0 for i in range(n)))
if __name__=='__main__':unittest.main()
