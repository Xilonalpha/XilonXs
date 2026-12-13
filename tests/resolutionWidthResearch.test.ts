import assert from 'node:assert/strict';
import {runResolutionWidthResearch} from '../src/core/resolutionWidthResearch';
const rows=runResolutionWidthResearch();
assert.equal(rows.length,6);
// PHP-1 requires its binary exclusion axiom, hence minimum width 2.
assert.equal(rows[0].exactWidth,2);
for(const row of rows){
 assert.ok(row.upper===null||row.lower<=row.upper);
 assert.ok(row.trials.every(t=>!(t.refutation&&(t.saturation||t.gameVerified))));
 console.log(JSON.stringify({name:row.name,lower:row.lower,upper:row.upper,exactWidth:row.exactWidth,trials:row.trials.map(t=>({width:t.width,refutation:t.refutation,saturation:t.saturation,gameVerified:t.gameVerified}))}));
}
