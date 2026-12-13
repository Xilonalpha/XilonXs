"""Run the CLI server and use the exact routes as the Studio UI."""
import json,re,subprocess,sys,urllib.request
from urllib.error import HTTPError

PORT=8896
u=f"http://127.0.0.1:{PORT}"
p=subprocess.Popen([sys.executable,"run.py","studio","--port",str(PORT)],stdout=subprocess.PIPE,text=True)
try:
    assert u in p.stdout.readline()
    with urllib.request.urlopen(u) as response:
        html=response.read().decode()
    token=re.search(r'const token="([^"]+)"',html)[1]
    def api(mode,data,secret=token):
        req=urllib.request.Request(u+"/run/"+mode,data=data,headers={'X-Xilon-Session':secret})
        try:
            with urllib.request.urlopen(req) as f:return f.status,json.load(f)
        except HTTPError as e:return e.code,json.load(e)
    for name in ('cover','assign','budget'):
        mode="domain-"+name
        assert 'data-domain="'+mode+'"' in html
        with urllib.request.urlopen(u+"/example/"+mode) as f:raw=json.load(f)['input'].encode()
        code,r=api(mode,raw); assert code==200 and r['status']=='OPTIMAL',r
        proof=r["evidence"]["replay_input"]
        code,replay=api("domain-replay",json.dumps(proof).encode());assert code==200 and replay["status"]=="CERTIFIED",replay
        proof["certificate"]["scope_sha256"]='0'*64
        code,bad=api("domain-replay",json.dumps(proof).encode());assert code==422 and bad["status"]=="REJECTED",bad
        print(name,r["evidence"]["summary"],"| HTTP replay accepted, tampering rejected")
    assert api("domain-cover",b"{}",secret="bad")[0]==403
    print("Bad session denied")
finally:
    p.terminate();p.wait(timeout=5)
