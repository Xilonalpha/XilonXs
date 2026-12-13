"""Start Studio in the local test process namespace and exercise its HTTP path."""
import json
from pathlib import Path
import re
import socket
import subprocess
import sys
import time
from urllib.request import Request, urlopen

def main():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1",0))
        port=sock.getsockname()[1]
    runner=subprocess.Popen([sys.executable,"-c",
        f"from unified.launcher import serve; serve({port})"],
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    try:
        base=f"http://127.0.0.1:{port}"
        assert "XILONAI Studio:" in runner.stdout.readline()
        with urlopen(base,timeout=10) as res:
            html=res.read().decode()
        token=re.search(r'const token="([^"]+)"',html)[1]
        assert 'id="mode"' in html and 'data-domain="rewind-pilot-xs"' in html
        def post(path,body):
            req=Request(base+"/run/"+path,data=body,
                headers={"Content-Type":"text/plain","X-Xilon-Session":token})
            with urlopen(req,timeout=25) as res:
                return json.load(res)
        d=post("rewind-pilot-xs",b"")
        assert d["status"]=="VERIFIED_PILOT"
        assert d["evidence"]["runtime_runs"]==28
        assert d["evidence"]["thresholds"]["128"]=={"before":8129,"after":1}
        # Round-trip the downloaded JSON's mathematical evidence without solver output.
        file_data=json.dumps(d).encode()
        z=json.loads(file_data)
        c=post("rewind-replay",json.dumps(z["evidence"]["replay_input"]).encode())
        assert c["status"]=="CERTIFIED_MINIMUM" and c["evidence"]["minimum_tests"]==1
        print("Studio HTTP: both pinned engines, 28 runs, JSON report round trip, exact minimum replay.")
    finally:
        runner.terminate()
        runner.wait(timeout=10)
if __name__=="__main__":
    main()
