import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import type { StudioReply } from './studioBridge';

export function runRewind(mode:'rewind'|'rewind-replay', input:unknown, root=resolve(process.cwd(),'studio_import/rewind/xilonai_mvp')):StudioReply {
  if(mode!=='rewind'&&mode!=='rewind-replay')return {status:'UNKNOWN',reason:'Unsupported Rewind mode'};
  let raw:string;
  try {raw=JSON.stringify(input,(_k,v)=>{
    if(typeof v==='number'&&(!Number.isFinite(v)||(Number.isInteger(v)&&!Number.isSafeInteger(v))))throw new Error('Unsafe number');
    return v;
  });}catch{return {status:'UNKNOWN',reason:'Invalid input'};}
  if(typeof raw!=='string'||Buffer.byteLength(raw)>450000)return {status:'UNKNOWN',reason:'Input exceeds budget'};
  const code='import json,sys; from unified.rewind import invoke; print(json.dumps(invoke(sys.argv[1],sys.stdin.buffer.read()),allow_nan=False))';
  const p=spawnSync('python3',['-c',code,mode],{cwd:root,input:raw,encoding:'utf8',timeout:120000,maxBuffer:8*1024*1024,shell:false});
  if(p.error||p.status!==0)return {status:'UNKNOWN',reason:p.error?.message??'Rewind execution failed'};
  try{JSON.parse(p.stdout);}catch{return {status:'UNKNOWN',reason:'Invalid Rewind response'};}
  return {status:'COMPLETED',result:p.stdout.trim()};
}
