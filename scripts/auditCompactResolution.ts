import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';

import {
  verifyCompactSaturation
} from '../src/core/compactResolutionVerifier';

import {
  verifyWidthLowerBound
} from '../src/core/resolutionLowerBound';

const root = path.resolve(
  'research_archive/etapa10_certified_resolution'
);

const output = path.resolve(
  'research_archive/etapa10_compact_certificates'
);

fs.mkdirSync(output, { recursive: true });

function compact(raw: number[][]): number[][] {
  const unique = new Map<string, number[]>();

  for (const c of raw) {
    const n = [...new Set(c)].sort((a,b) => a-b);
    unique.set(n.join(','), n);
  }

  const sorted = [...unique.values()]
    .sort((a,b) => a.length - b.length);

  const retained: number[][] = [];

  for (const c of sorted) {
    const target = new Set(c);

    if (retained.some(a =>
      a.every(x => target.has(x))
    )) continue;

    retained.push(c);
  }

  return retained;
}

let checked = 0;
let originalTotal = 0;
let compactTotal = 0;
let originalPairs = 0;
let compactPairs = 0;
let originalMs = 0;
let compactMs = 0;

const records = [];

for (const file of fs.readdirSync(root).sort()) {
  if (!file.endsWith('.json') ||
      file === 'summary.json') continue;

  const d = JSON.parse(
    fs.readFileSync(path.join(root,file),'utf8')
  );

  for (const t of d.resolution.trials) {
    const raw = t.saturationCertificate;

    if (!Array.isArray(raw)) continue;

    const start1 = performance.now();

    const old = verifyWidthLowerBound(
      d.cnf.clauses, raw, t.width, 20000000
    );

    originalMs += performance.now() - start1;

    if (old.status !== 'VERIFIED' || !old.verified) {
      throw new Error(
        'Original certificate failed: ' +
        d.name + ' width=' + t.width
      );
    }

    const reduced = compact(raw);
    const start2 = performance.now();

    const audit = verifyCompactSaturation(
      d.cnf.clauses, reduced, t.width, 20000000
    );

    compactMs += performance.now() - start2;

    assert.equal(
      audit.verified, true,
      d.name + ' width=' + t.width
    );

    if (audit.status !== 'VERIFIED' || !audit.verified) {
      throw new Error('Compact verification failed');
    }

    checked++;
    originalTotal += raw.length;
    compactTotal += reduced.length;
    originalPairs += old.pairsExamined;
    compactPairs += audit.pairsExamined;

    const record = {
      name: d.name,
      width: t.width,
      originalClauses: raw.length,
      compactClauses: reduced.length,
      originalPairs: old.pairsExamined,
      compactPairs: audit.pairsExamined,
      verified: true,
      cnf: d.cnf,
      certificate: reduced
    };

    records.push(record);

    fs.writeFileSync(
      path.join(output,
        d.name + '_w' + t.width + '.json'),
      JSON.stringify(record, null, 2)
    );

    console.log(
      'VERIFIED', d.name,
      'width=' + t.width,
      raw.length + ' -> ' + reduced.length
    );
  }
}

assert.ok(checked > 0);

const summary = {
  certificatesVerified: checked,
  originalTotal,
  compactTotal,
  removed: originalTotal - compactTotal,
  reductionPercent: originalTotal
    ? 100 * (1 - compactTotal / originalTotal)
    : 0,
  originalPairs,
  compactPairs,
  originalMs,
  compactMs
};

fs.writeFileSync(
  path.join(output, 'summary.json'),
  JSON.stringify(summary, null, 2)
);

console.log('\n===== COMPACT CERTIFICATE AUDIT =====');
console.log(JSON.stringify(summary, null, 2));
