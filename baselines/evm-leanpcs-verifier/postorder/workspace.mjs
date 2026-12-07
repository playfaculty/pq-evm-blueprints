import fs from 'node:fs';
import assert from 'node:assert/strict';
import {replay} from './src/capture.mjs?variant=v7';

const fixtures = JSON.parse(fs.readFileSync('baseline/artifacts/vectors-v7.json'));
const rows = [];
for (const [profile, name] of [[1,'mca128'],[2,'johnson128']]) {
  for (const [key, fixture] of Object.entries(fixtures[name])) {
    const rounds = [];
    globalThis.record = (depth, indices, _start, siblingCount) => {
      let occupied = new Set(indices);
      let height = 0, forks = 0, unary = 0, bulkStores = 0;
      while (occupied.size > 1) {
        const parents = new Set(Array.from(occupied, i => i >> 1));
        const both = occupied.size - parents.size;
        forks += both;
        unary += parents.size - both;
        bulkStores += 1 + 2 * parents.size;
        occupied = parents;
        height++;
      }
      assert.equal(siblingCount, unary + depth - height);
      assert.equal(indices.length, forks + 1);
      const stackStores = 1 + 2 * (indices.length - 1);
      assert.equal(bulkStores + 1, stackStores + height + 2 * unary);
      rounds.push({depth, queries: indices.length, siblingCount, height, forks, unary, bulkStores, stackStores});
    };
    assert.ok(replay(profile,fixture.depsHash,fixture.claimCount,fixture.whirProofHex).accepted);
    assert.equal(rounds.length,4);
    const total = field => rounds.reduce((sum, r) => sum + r[field],0);
    rows.push({profile: name,key,rounds,bulkStores:total('bulkStores'),stackStores:total('stackStores'),
      savedStores:total('bulkStores') - total('stackStores')});
  }
}
fs.writeFileSync('review/workspace-stores.json',JSON.stringify(rows,null,2)+'\n');
for (const row of rows) console.log(row.profile,row.key,row.bulkStores,row.stackStores,row.savedStores);
