import assert from 'node:assert/strict';
import {multiproof, uint} from './src/whir-dfs.mjs?variant=v7';

// A subtree finishes at its right endpoint in a left-to-right depth-first traversal.
// At a common endpoint, the deeper parent finishes first.
function orderedAddresses(indices, depth) {
  let frontier = new Set(indices);
  const missing = [];
  for (let height = 0; height < depth; height++) {
    const parents = new Set();
    for (const idx of frontier) {
      const parent = Math.floor(idx / 2);
      if (!frontier.has(idx ^ 1)) missing.push({height, idx: idx ^ 1, end: (parent + 1) * 2 ** (height + 1)});
      parents.add(parent);
    }
    frontier = parents;
  }
  return missing.sort((a,b) => a.end - b.end || a.height - b.height);
}
let cases = 0;
for (let d = 0; d <= 4; d++) {
  const n = 2 ** d;
  const levels = Array.from({length: d}, (_,h) => Array.from({length: 2 ** (d-h)}, (_,idx) => uint((h+1) * n + idx, 32)));
  const tree = {node: (h, idx) => levels[h][idx]};
  for (let bits = 1; bits < 2 ** n; bits++) {
    const leaves = Array.from({length: n}, (_, idx) => idx).filter(idx => bits & (1 << idx));
    const expected = orderedAddresses(leaves, d).map(({height,idx}) => tree.node(height,idx));
    const emitted = multiproof(tree, leaves, d);
    assert.deepEqual(emitted, Buffer.concat([uint(expected.length,2),...expected]));
    cases++;
  }
}
console.log(cases, 'complete-tree opening subsets match independent right-endpoint ordering');
