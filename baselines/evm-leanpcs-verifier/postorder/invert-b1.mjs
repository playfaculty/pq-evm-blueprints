import fs from 'node:fs';
import assert from 'node:assert/strict';
import {replay as depthReplay} from './src/captureDfs.mjs?variant=v7';
import {replay as levelReplay} from './src/whir-v4.mjs?variant=v7';
import {foldQueried} from './traversal.mjs';
const fixture = JSON.parse(fs.readFileSync('review/v7-honest-b1.json'));
const raw=Buffer.from(fixture.whirProofHex.slice(2),'hex');
const result=Buffer.from(raw);
globalThis.record=(depth,q,start,count)=>{
  const nodes=new Map();
  let used=0;
  foldQueried(q,depth,()=>0,(h,i)=>{
    nodes.set(h+'/'+i,raw.subarray(start+32*used,start+32*++used));
  },()=>0);
  assert.equal(used,count);
  let active=new Set(q);
  let sent=0;
  for(let height=0;height<depth;height++) {
    const parents=new Set();
    for(const i of active) {
      if (!active.has(i^1)){
        const id=height+'/'+(i^1);
        nodes.get(id).copy(result,start+32*sent++);
        nodes.delete(id);
      }
      parents.add(i>>1);
    }
    active=parents;
  }
  assert.equal(sent,count);
  assert.equal(nodes.size,0);
};
assert.ok(depthReplay(2,fixture.depsHash,1,fixture.whirProofHex).accepted);
fixture.whirProofHex='0x'+result.toString('hex');
assert.ok(levelReplay(2,fixture.depsHash,1,fixture.whirProofHex).accepted);
fs.writeFileSync('review/v7-honest-b1-original.json',JSON.stringify(fixture)+'\n');
