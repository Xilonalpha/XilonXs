"""Local browser UI, standard library only. Not a public network service."""
from http.server import BaseHTTPRequestHandler, HTTPServer
import json,service,argparse
from pathlib import Path
ROOT=Path(__file__).resolve().parent
HTML='''<!doctype html><html lang="ro"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>XILONAI MVP 0.2</title><style>body{font:16px system-ui;background:#101827;color:#e5e7eb;max-width:900px;margin:32px auto;padding:16px}textarea,pre{box-sizing:border-box;width:100%;background:#1e293b;color:#e5e7eb;padding:16px;border:1px solid #475569;border-radius:8px;white-space:pre-wrap}button,select{padding:12px;margin:8px 0;border-radius:8px}button{background:#99f6e4;color:#102030;border:0}</style><h1>XILONAI MVP 0.2</h1><p>Motor matematic local • cereri JSON • registru SQLite</p><select id="example"><option value="adaptive">Fezabilitate adaptivă</option><option value="optimize">Optimizare</option><option value="pareto">Frontieră Pareto</option></select><button id="load">Încarcă exemplu</button><textarea id="req" rows="14"></textarea><button id="run">Execută</button><pre id="out">Rezultatul apare aici.</pre><script>const q=id=>document.getElementById(id);const examples={pareto:{operation:'pareto',problem:{constraints:{dimension:2,box:[[0,4],[0,4]],rows:[[-1,-1,-4]]},objectives:[[1,0],[0,1]]}},adaptive:{operation:'adaptive',problem:{dimension:1,box:[[0,10]],rows:[[2,1],[-2,-1]]}},optimize:{operation:'optimize',problem:{constraints:{dimension:2,box:[[0,10],[0,10]],rows:[[-1,-1,-8]]},objectives:[[3,5]]}}};q('load').onclick=()=>q('req').value=JSON.stringify(examples[q('example').value],null,2);q('load').click();q('run').onclick=async()=>{q('run').disabled=true;try{const r=await fetch('/job',{method:'POST',headers:{'Content-Type':'application/json'},body:q('req').value});q('out').textContent=JSON.stringify(await r.json(),null,2)}catch(e){q('out').textContent=String(e)}finally{q('run').disabled=false}};</script></html>'''
def handler(db):
 class Handler(BaseHTTPRequestHandler):
    def reply(self,status,data,kind):
        self.send_response(status);self.send_header('Content-Type',kind);self.send_header('Content-Length',str(len(data)));self.send_header('X-Content-Type-Options','nosniff');self.end_headers();self.wfile.write(data)
    def do_GET(self):
        self.reply(200,HTML.encode(),'text/html; charset=utf-8') if self.path=='/' else self.reply(404,b'{}','application/json')
    def do_POST(self):
        try:
            if self.path!='/job' or self.headers.get_content_type()!='application/json':raise ValueError('invalid request')
            n=int(self.headers.get('Content-Length','0'))
            if not 0<n<=262144:raise ValueError('request size')
            req=json.loads(self.rfile.read(n));out=service.execute(req,db);self.reply(200,service.canonical(out).encode(),'application/json')
        except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError):self.reply(400,b'{"error":"invalid request or resource limit"}','application/json')
 return Handler
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--port',type=int,default=8767);p.add_argument('--db',default='jobs.sqlite');a=p.parse_args();print(f'http://127.0.0.1:{a.port}',flush=True);HTTPServer(('127.0.0.1',a.port),handler(a.db)).serve_forever()
