import unittest,tempfile,os,json
from pathlib import Path
from unittest.mock import patch
from unified.engines import perform
class Merge(unittest.TestCase):
 def test_all_modes(self):
  with tempfile.TemporaryDirectory() as d,patch.dict(os.environ,{'XILON_JOBS_DB':d+'/jobs.db'}):
   for m in ('adaptive','optimize','pareto','signed','batch','parallel'):
    with self.subTest(m=m):
     r=perform(m+'-job',Path('examples/'+m+'-merged.json').read_bytes())
     self.assertEqual(r['status'],'COMPUTED');self.assertIn('result',r['evidence'])
 def test_reject(self):
  with self.assertRaises(ValueError):perform('signed-job',b'{"operation":"unknown","problem":{}}')
