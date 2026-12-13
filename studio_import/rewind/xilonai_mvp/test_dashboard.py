import unittest,tempfile,threading,urllib.request,json,dashboard
from http.server import HTTPServer
class TestDashboard(unittest.TestCase):
 def test_http(self):
    with tempfile.TemporaryDirectory() as d:
        s=HTTPServer(('127.0.0.1',0),dashboard.handler(d+'/jobs.sqlite'));t=threading.Thread(target=s.serve_forever);t.start()
        try:
            url='http://127.0.0.1:'+str(s.server_port)
            with urllib.request.urlopen(url) as r:self.assertIn(b'XILONAI MVP 0.2',r.read())
            req={'operation':'adaptive','problem':{'dimension':1,'box':[[0,5]],'rows':[[1,5]]}}
            with urllib.request.urlopen(urllib.request.Request(url+'/job',json.dumps(req).encode(),{'Content-Type':'application/json'})) as r:self.assertEqual(json.load(r)['result']['status'],'WITNESS')
        finally:s.shutdown();t.join();s.server_close()
