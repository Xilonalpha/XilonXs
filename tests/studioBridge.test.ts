import assert from 'node:assert/strict';
import { mkdtempSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { runStudioOperation } from '../src/core/studioBridge';

const root = mkdtempSync(join(tmpdir(), 'xilon-studio-'));
try {
  assert.equal(runStudioOperation({operation:'sparse',problem:{}},root).status,'UNKNOWN');
  writeFileSync(join(root,'service.py'), 'def dispatch(req):\n    return {"exact": 2**100}\n');
  assert.equal(runStudioOperation({operation:'invalid',problem:{}},root).status,'UNKNOWN');
  assert.equal(runStudioOperation({operation:'sparse',problem:{n:Number.MAX_SAFE_INTEGER+1}},root).status,'UNKNOWN');
  const result = runStudioOperation({operation:'sparse',problem:{}},root);
  assert.equal(result.status,'COMPLETED');
  if(result.status==='COMPLETED') assert.match(result.result,/1267650600228229401496703205376/);
  writeFileSync(join(root,'service.py'), 'def dispatch(req):\n    raise ValueError("failure")\n');
  assert.equal(runStudioOperation({operation:'sparse',problem:{}},root).status,'UNKNOWN');
  console.log('[PASS] Studio bridge protocol regression (synthetic fixture only)');
} finally { rmSync(root,{recursive:true,force:true}); }
