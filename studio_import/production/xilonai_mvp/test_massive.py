import unittest,random,tempfile,copy,sqlite3
import graph,checkpoint,service
from contextlib import closing
class Massive(unittest.TestCase):
    def test_graph_random(self):
        r=random.Random(12)
        for _ in range(500):
            n=r.randrange(1,12); p={'n':n,'source':0,'edges':[[r.randrange(n),r.randrange(n),r.randrange(20)] for _ in range(40)]}
            d=[None]*n; d[0]=0
            for _ in range(n):
                for u,v,w in p['edges']:
                    if d[u] is not None and (d[v] is None or d[v]>d[u]+w): d[v]=d[u]+w
            self.assertEqual(graph.solve(p)['distance'],d)
    def test_graph_tamper(self):
        p={'n':2,'source':0,'edges':[[0,1,3]]}; c=graph.solve(p); c['distance'][1]=4
        with self.assertRaises(ValueError): graph.verify(p,c)
    def test_cycle(self):
        p={'n':3,'source':0,'edges':[[1,2,0],[2,1,0]]}
        with self.assertRaises(ValueError): graph.verify(p,{'distance':[0,0,0],'parent':[None,1,0]})
    def test_resume(self):
        p={'dimension':1,'rows':[[2,1],[-2,-1]],'box':[[0,10]]}; state=None
        for _ in range(100):
            out=checkpoint.advance(p,state,1)
            if out['status']!='UNRESOLVED': break
            state=out['checkpoint']
        self.assertEqual(out['status'],'CERTIFIED')
    def test_tamper(self):
        p={'dimension':1,'rows':[[1,2]],'box':[[0,10]]}; out=checkpoint.advance(p,None,1); state=out['checkpoint']; state['tree']=['row',0]
        with self.assertRaises(ValueError): checkpoint.advance(p,state)
    def test_ledger(self):
        with tempfile.TemporaryDirectory() as d:
            path=d+'/jobs.db'; req={'operation':'graph','problem':{'n':1,'source':0,'edges':[]}}; out=service.execute(req,path)
            with closing(sqlite3.connect(path)) as db: self.assertEqual(db.execute('select id from jobs').fetchone()[0],out['job_id'])
