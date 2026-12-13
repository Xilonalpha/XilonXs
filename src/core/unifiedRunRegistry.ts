import { createHash, randomUUID } from 'node:crypto';
import { mkdirSync, writeFileSync, readFileSync, linkSync, unlinkSync } from 'node:fs';
import { resolve } from 'node:path';

const digest = (s: string) => createHash('sha256').update(s,'utf8').digest('hex');
const limit = 16 * 1024 * 1024;
export class UnifiedRunRegistry {
  constructor(private root = resolve(process.cwd(),'research_archive','unified_runs')) {}
  record(engine: 'XILONXS' | 'STUDIO_PRODUCTION' | 'STUDIO_REWIND' | 'RESEARCH_CAMPAIGN', requestJson: string, resultJson: string): string {
    if (Buffer.byteLength(requestJson)+Buffer.byteLength(resultJson)>limit) throw new Error('Record exceeds budget');
    JSON.parse(requestJson); JSON.parse(resultJson);
    const raw = JSON.stringify({schema:'xilon.run/v1',engine,requestJson,resultJson,verification:'NOT_ESTABLISHED_BY_STORAGE'});
    const id = digest(raw);
    mkdirSync(this.root,{recursive:true});
    const dest = resolve(this.root,id+'.json');
    const tmp = resolve(this.root,'.'+randomUUID()+'.tmp');
    writeFileSync(tmp,raw,{flag:'wx',mode:0o600});
    try {
      try { linkSync(tmp,dest); }
      catch(e) {
        if ((e as NodeJS.ErrnoException).code !== 'EEXIST') throw e;
        if (readFileSync(dest,'utf8') !== raw) throw new Error('Registry integrity conflict');
      }
    } finally { unlinkSync(tmp); }
    return id;
  }
  read(id: string) {
    if (!/^[a-f0-9]{64}$/.test(id)) throw new Error('Invalid run ID');
    const raw = readFileSync(resolve(this.root,id+'.json'),'utf8');
    if (digest(raw)!==id) throw new Error('Registry integrity mismatch');
    return JSON.parse(raw) as {schema:'xilon.run/v1';engine:string;requestJson:string;resultJson:string;verification:'NOT_ESTABLISHED_BY_STORAGE'};
  }
}
