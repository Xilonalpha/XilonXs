import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import { existsSync } from 'node:fs';

const operations = new Set([
  'multiproduct','verify-multiproduct','production','verify-production',
  'transport','verify-transport','exact-certificate','verify-exact-certificate',
  'pareto','verify-pareto','optimize','verify-optimize','adaptive','verify-adaptive',
  'schedule','signed-binary','verify-signed-binary','sparse','carry','affine',
  'diophantine','symbolic','symmetry','unbounded','structural','orchestrate',
  'combinatorics','verify-combinatorics','graph','bounded','verify-graph','verify-bounded'
]);
export type StudioReply =
  | { status: 'COMPLETED'; result: string }
  | { status: 'UNKNOWN'; reason: string };

export function runStudioOperation(request: unknown, studioRoot = process.env.XILON_STUDIO_ROOT ?? resolve(process.cwd(), 'studio')): StudioReply {
  const unknown = (reason: string): StudioReply => ({status:'UNKNOWN',reason});
  if (!request || typeof request !== 'object' || Array.isArray(request)) return unknown('Invalid request');
  const req = request as Record<string, unknown>;
  if (typeof req.operation !== 'string' || !operations.has(req.operation)) return unknown('Unsupported operation');
  if (!req.problem || typeof req.problem !== 'object' || Array.isArray(req.problem)) return unknown('Invalid problem');
  if (!studioRoot || !existsSync(resolve(studioRoot,'service.py'))) return unknown('Studio service not installed');
  let input: string;
  try { input = JSON.stringify(req, (_k,v) => {
    if (typeof v === 'number' && (!Number.isFinite(v) || (Number.isInteger(v) && !Number.isSafeInteger(v)))) throw new Error('Unsafe number');
    return v;
  }); } catch { return unknown('Request cannot be encoded exactly'); }
  if (Buffer.byteLength(input) > 1024*1024) return unknown('Request exceeds size budget');
  const code = 'import json,sys,service; print(json.dumps(service.dispatch(json.load(sys.stdin)),allow_nan=False))';
  const proc = spawnSync('python3',['-c',code],{cwd:resolve(studioRoot),input,encoding:'utf8',timeout:120000,maxBuffer:8*1024*1024,shell:false});
  if (proc.error || proc.status !== 0) return unknown(proc.error?.message ?? 'Studio process failed');
  // Keep the exact JSON text: parsing Python integers as JS numbers can lose precision.
  try { JSON.parse(proc.stdout); } catch { return unknown('Invalid Studio response'); }
  return {status:'COMPLETED',result:proc.stdout.trim()};
}
