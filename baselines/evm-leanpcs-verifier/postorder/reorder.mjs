import fs from 'node:fs';
import {replay} from './src/capture.mjs?variant=v7';
const fixtures=JSON.parse(fs.readFileSync('baseline/artifacts/vectors-v7.json'));
let sum=0;
for (const [profile,name] of [[1,'mca128'],[2,'johnson128']]) {
  for (const [key,row] of Object.entries(fixtures[name])) {
    const original=Buffer.from(row.whirProofHex.slice(2),'hex');
    const output=Buffer.from(original);
    let rewritten=0;
    globalThis.record=(depth,indices,start,count)=>{
      const originalNodes=new Map();
      let active=new Set(indices), read=0;
      for(let h=0;h<depth;h++){
        const parents=new Set();
        for(const i of active) {
          if(!active.has(i^1)){originalNodes.set(h+'/'+(i^1),original.subarray(start+32*read,start+32*(read+1)));read++;}
          parents.add(i>>1);
        }
        active=parents;
      }
      if(read!==count)throw Error('node identity count');
      const visit=(h,i,chosen)=>{
        if(h===0)return;
        const cut=(2*i+1)*2**(h-1);
        const left=chosen.filter(x=>x<cut),right=chosen.filter(x=>x>=cut);
        if(left.length)visit(h-1,2*i,left);
        if(right.length)visit(h-1,2*i+1,right);
        if(left.length&&right.length)return;
        const id=(h-1)+'/'+(2*i+(left.length?1:0));
        const node=originalNodes.get(id);
        if(!node)throw Error('missing sibling '+id);
        node.copy(output,start+32*written);written++;originalNodes.delete(id);
      };
      let written=0;visit(depth,0,indices);
      if(written!==count||originalNodes.size)throw Error('bad permutation');
      rewritten+=count;
    };
    const ret=replay(profile,row.depsHash,row.claimCount,row.whirProofHex);
    if(!ret.accepted||rewritten===0)throw Error(JSON.stringify(ret));
    row.whirProofHex='0x'+output.toString('hex');sum+=rewritten;
    console.log(name,key,original.length,rewritten);
  }
}
console.log('siblings reordered',sum);
fs.writeFileSync('variant/artifacts/vectors-v7.json',JSON.stringify(fixtures));
