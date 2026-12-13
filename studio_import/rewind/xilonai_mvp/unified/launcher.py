from http.server import BaseHTTPRequestHandler,ThreadingHTTPServer
import json,re,secrets
from pathlib import Path
from .engines import ROOT,Missing,perform
BASE={"rule-diff":"rule-diff.json","rule-diff-replay":"rule-diff-replay.json","exact-job":"exact-job.json","structural-job":"structural-job.json","combinatorics-job":"combinatorics-job.json","orchestrate-job":"orchestrate-job.json","sat-lrat":"sat-lrat.json","sat-drat":"sat-drat.json","carry":"carry.json","symbolic":"symmetry.json","symmetry":"symmetry.json","unbounded":"unbounded.json","graph-job":"graph-job.json","save-job":"graph-job.json","resolution-width":"resolution-width.json","addition-chain":"addition-chain.json","schedule":"conflict.csv","schedule-lean":"conflict.csv","integer":"integer.json","resolution":"resolution.json","sparse":"sparse.json","diophantine":"diophantine.json","affine":"affine.json","shifts":"shifts.json","shifts-start":"shifts.json","shifts-resume":"shifts-resume.json"}
BASE.update({m+"-job":m+"-merged.json" for m in ("adaptive","optimize","pareto","signed","batch","parallel")})
BASE.update({"allocation":"allocation.json","allocation-replay":"allocation-replay.json"})
BASE.update({m:m+".json" for m in ("domain-cover","domain-assign","domain-budget","domain-replay")})
BASE.update({"rewind":"rewind.json","rewind-replay":"rewind-replay.json"})
MODES=tuple(BASE)+("rewind-pilot-xs","fir","binomial","allagan","clift","clift-scope")

def serve(port=8779):
    token=secrets.token_urlsafe(24)
    class Handler(BaseHTTPRequestHandler):
        def log_message(self,*a):pass
        def body(self,status,raw,mime="application/json; charset=utf-8"):
            self.send_response(status)
            self.send_header("Content-Type",mime)
            self.send_header("Content-Length",str(len(raw)))
            self.send_header("Cache-Control","no-store")
            self.send_header("X-Content-Type-Options","nosniff")
            self.send_header("Referrer-Policy","no-referrer")
            self.send_header("Content-Security-Policy","default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; base-uri 'none'; frame-ancestors 'none'")
            self.end_headers();self.wfile.write(raw)
        def allowed_host(self):
            return self.headers.get("Host") in {f"127.0.0.1:{port}",f"localhost:{port}"}
        def js(self,status,data):self.body(status,json.dumps(data,ensure_ascii=True).encode())
        def do_GET(self):
            if not self.allowed_host():return self.js(403,{"status":"FORBIDDEN"})
            if self.path=="/":
                return self.body(200,(ROOT/"unified"/"workbench.html").read_bytes().replace(b"%%TOKEN%%",token.encode()),"text/html; charset=utf-8")
            if self.path.startswith("/example/"):
                mode=self.path.rsplit("/",1)[1]
                if mode in BASE:return self.js(200,{"input":(ROOT/"examples"/BASE[mode]).read_text()})
            return self.js(404,{"status":"UNKNOWN"})
        def do_POST(self):
            if not self.allowed_host() or self.headers.get("X-Xilon-Session")!=token:return self.js(403,{"status":"FORBIDDEN"})
            match=re.fullmatch(r"/run/([a-z-]+)",self.path)
            if not match or match[1] not in MODES:return self.js(404,{"status":"UNKNOWN"})
            try:
                n=int(self.headers.get("Content-Length","-1"))
                if not 0<=n<=500000:return self.js(413,{"status":"INVALID_INPUT"})
                raw=self.rfile.read(n)
                return self.js(200,perform(match[1],raw))
            except Missing as e:return self.js(200,{"status":"ENGINE_UNAVAILABLE","detail":str(e)})
            except (ValueError,TypeError,KeyError,RecursionError) as e:return self.js(422,{"status":"REJECTED","detail":str(e)[:1500]})
    with ThreadingHTTPServer(("127.0.0.1",port),Handler) as server:
        print(f"XILONAI Studio: http://127.0.0.1:{port}",flush=True)
        try:server.serve_forever()
        except KeyboardInterrupt:return

if __name__=="__main__":serve()
