import { useState, useRef } from 'react';

const examples = {
  STUDIO: {kind:'STUDIO',request:{operation:'sparse',problem:{terms:[[0,1],[128,1]]}}},
  XILONXS: {kind:'PARAMETRIC_ADDITION_CHAIN',schema:'2^k-1'},
  REWIND: {kind:'REWIND',mode:'rewind',request:{"before_csv":"rule,lhs,rhs,max_gap\na_hi,A,Z,5\na_lo,Z,A,0\nb_hi,B,Z,5\nb_lo,Z,B,0\nc_hi,C,Z,5\nc_lo,Z,C,0\n","after_csv":"rule,lhs,rhs,max_gap\na_hi,A,Z,5\na_lo,Z,A,0\nb_hi,B,Z,5\nb_lo,Z,B,0\nc_hi,C,Z,5\nc_lo,Z,C,0\na_fast,A,Z,3\na_slow,Z,A,-2\nb_fast,B,Z,3\nc_fast,C,Z,3\n"}}
};
export function UnifiedLabView(){
  const [input,setInput]=useState(JSON.stringify(examples.STUDIO,null,2));
  const [output,setOutput]=useState('');
  const [id,setId]=useState('');
  const [busy,setBusy]=useState(false);
  const [error,setError]=useState('');
  const stop=useRef(false);
  const [checkpoint,setCheckpoint]=useState('');
  const [adaptive,setAdaptive]=useState(false);
  async function runAdaptive(){
    stop.current=false;setAdaptive(true);setBusy(true);setError('');
    let current=checkpoint||null;
    try{
      do{
        const response=await fetch('/api/research/unified/adaptive-width',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({checkpointId:current})});
        const data=await response.json();
        if(!response.ok)throw new Error(data.error||'HTTP '+response.status);
        current=data.checkpointId;setCheckpoint(data.checkpointId);setId(data.checkpointId);
        setOutput(JSON.stringify(data,null,2));
        if(data.pending===0)break;
      }while(!stop.current);
    }catch(e){setError(e instanceof Error?e.message:String(e));}
    finally{setAdaptive(false);setBusy(false);}
  }
  async function execute(retrieve=false){
    setBusy(true);setError('');setOutput('');
    try{
      if(retrieve&&!/^[a-f0-9]{64}$/.test(id))throw new Error('Identificator SHA-256 invalid');
      const body=retrieve?undefined:JSON.stringify(JSON.parse(input));
      const response=await fetch(retrieve?'/api/research/unified/run/'+id:'/api/research/unified/run',retrieve?{}:{method:'POST',headers:{'Content-Type':'application/json'},body});
      const data=await response.json();
      if(!response.ok)throw new Error(data.error||'Eroare HTTP '+response.status);
      setOutput(JSON.stringify(data,null,2));
      if(typeof data.runId==='string')setId(data.runId);
    }catch(e){setError(e instanceof Error?e.message:String(e));}
    finally{setBusy(false);}
  }
  async function discover(mode:'binary'|'divisibility'|'resolution'){
    setBusy(true);setError('');setOutput('');
    try{
      const response=await fetch('/api/research/unified/discovery',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({mode})});
      const data=await response.json();
      if(!response.ok)throw new Error(data.error||'Eroare HTTP '+response.status);
      setOutput(JSON.stringify(data,null,2));
      if(typeof data.runId==='string')setId(data.runId);
    }catch(e){setError(e instanceof Error?e.message:String(e));}
    finally{setBusy(false);}
  }
  return <section className="space-y-5">
    <h2 className="text-xl font-semibold">Laborator matematic unificat</h2>
    <p className="text-sm text-slate-600">Execută probleme prin motoarele originale. Un rezultat COMPLETED nu implică validare matematică independentă.</p>
    <div className="flex flex-wrap gap-2">{Object.entries(examples).map(([name,value])=><button key={name} disabled={busy} className="border rounded px-3 py-2" onClick={()=>setInput(JSON.stringify(value,null,2))}>{name}</button>)}</div>
    <p className="text-xs text-slate-500">Exemplul Rewind folosește regulile originale din suita de referință; le poți modifica în editor.</p>
    <label className="block text-sm font-medium" htmlFor="unified-input">Problemă JSON</label>
    <textarea id="unified-input" disabled={busy} className="w-full min-h-64 border rounded-lg p-3 font-mono text-sm" value={input} onChange={e=>setInput(e.target.value)}/>
    <button disabled={busy} className="bg-blue-900 text-white rounded px-4 py-2 disabled:opacity-50" onClick={()=>void execute()}>{busy?'Se procesează…':'Execută și arhivează'}</button>
    <div className="border rounded-lg p-4 space-y-3">
      <h3 className="font-semibold">Cercetare experimentală</h3>
      <p className="text-sm">Ipoteze deduse din date, contraexemple și certificate exacte unde sunt disponibile. Originalitatea și validarea Lean nu sunt implicite.</p>
      <div className="flex flex-wrap gap-2">
        <button disabled={busy} className="border rounded px-3 py-2" onClick={()=>void discover('binary')}>Ipoteze Hamming</button>
        <button disabled={busy} className="border rounded px-3 py-2" onClick={()=>void discover('divisibility')}>Certificate de divizibilitate</button>
        <button disabled={busy} className="border rounded px-3 py-2" onClick={()=>void discover('resolution')}>Complexitatea rezoluției — PHP și Tseitin</button>
      </div>
    </div>
    <div className="border rounded-lg p-4 space-y-3">
      <h3 className="font-semibold">Campanie adaptivă autonomă</h3>
      <input aria-label="Checkpoint campanie" disabled={busy} className="w-full border rounded p-2 font-mono text-xs" placeholder="Checkpoint SHA-256 (gol pentru campanie nouă)" value={checkpoint} onChange={e=>setCheckpoint(e.target.value)}/>
      <div className="flex flex-wrap gap-2">
        <button disabled={busy} className="border rounded px-3 py-2" onClick={()=>void runAdaptive()}>{checkpoint?'Reia cercetarea':'Pornește cercetarea'}</button>
        <button disabled={!adaptive} className="border rounded px-3 py-2" onClick={()=>{stop.current=true;}}>Oprește după runda curentă</button>
      </div>
    </div>
    <label className="block text-sm font-medium" htmlFor="unified-id">Identificator experiment</label>
    <div className="flex flex-wrap gap-2"><input id="unified-id" disabled={busy} className="flex-1 min-w-0 border rounded p-2 font-mono text-xs" value={id} onChange={e=>setId(e.target.value)}/><button disabled={busy} className="border rounded px-3" onClick={()=>void execute(true)}>Recuperează</button></div>
    {error&&<p role="alert" className="text-red-700">{error}</p>}
    {output&&<pre className="overflow-auto max-h-[36rem] bg-white border rounded-lg p-4 text-xs whitespace-pre-wrap break-all">{output}</pre>}
  </section>;
}
