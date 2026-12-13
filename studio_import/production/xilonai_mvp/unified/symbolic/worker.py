"""Sandboxed-by-process integration of the previous portable resume modules."""
from pathlib import Path
import json,sys,hashlib
import cells,resume

root=Path(sys.argv[1]);mode=sys.argv[2];z=json.load(sys.stdin)
def can(x):return json.dumps(x,ensure_ascii=True,sort_keys=True,separators=(',',':')).encode()
mods=cells.load(root)
try:
    if mode in ("shifts","shifts-start"):
        spec=z
        raw=can(spec)
        if mode=="shifts":
            c=cells.make(raw,mods)
            answer=dict(status="CERTIFIED",problem=spec,certificate=c,result=cells.replay(raw,c,mods))
        else:
            f=resume.freeze(raw,mods,7)
            paths=sorted(resume.frontier(raw,mods,f))
            answer=dict(status="UNRESOLVED",problem=spec,frontier=f,open=paths,resume_input=dict(problem=spec,frontier=f))
    else:
        cells.require(set(z)=={"problem","frontier"},"expected problem and frontier")
        spec=z["problem"];f=z["frontier"];raw=can(spec)
        paths=sorted(resume.frontier(raw,mods,f))
        cells.require(len(paths)<=48,"too many open paths for single-shot resumption")
        g=cells.module("graft",root/"xilon_sorted_rises"/"xilon_checkpoint_core.py").graft
        groups=[ps for ps in (paths[::2],paths[1::2]) if ps]
        shards=[resume.worker(raw,mods,f,ps) for ps in groups]
        c,result=resume.merge(raw,mods,f,shards,g,True)
        answer=dict(status="CERTIFIED",problem=spec,certificate=c,result=result,resumed=len(paths),verified_shards=len(shards))
except RuntimeError as err:
    if "cap" not in str(err) and "budget" not in str(err):raise
    answer=dict(status="UNRESOLVED",detail=str(err))
blob=can(answer)
if len(blob)>450000:
    blob=can(dict(status="UNRESOLVED",detail="portable receipt byte limit"))
print(blob.decode())
