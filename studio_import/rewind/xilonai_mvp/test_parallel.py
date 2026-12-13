import unittest,tempfile,sqlite3
from contextlib import closing
import parallel,service
class Parallel(unittest.TestCase):
 def test_mixed(self):
    jobs=[{'operation':'graph','problem':{'n':2,'source':0,'edges':[[0,1,i]]}} for i in range(20)]
    jobs += [{'operation':'adaptive','problem':{'dimension':1,'box':[[0,10]],'rows':[[2,1],[-2,-1]]}}]
    with tempfile.TemporaryDirectory() as d:
      path=d+'/db';r=parallel.run(jobs,path,3)
      self.assertEqual([x['result'] for x in r],[service.dispatch(j) for j in jobs])
      with closing(sqlite3.connect(path)) as c:self.assertEqual(c.execute('select count(*) from jobs').fetchone()[0],21)
 def test_invalid(self):
    with self.assertRaises(ValueError):parallel.run([{'operation':'parallel','problem':{}}],':memory:')
 def test_resume(self):
    p={'dimension':1,'box':[[0,10]],'rows':[[2,1],[-2,-1]]}
    with tempfile.TemporaryDirectory() as d:
      r=parallel.run([{'operation':'bounded','problem':p,'budget':1}],d+'/db',2,20)
      self.assertEqual(r[0]['result']['status'],'CERTIFIED')
