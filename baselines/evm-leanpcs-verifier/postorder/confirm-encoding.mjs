import fs from 'node:fs';
import {replay} from './src/whir-dfs.mjs?variant=v7';
const fixtures=JSON.parse(fs.readFileSync('variant/artifacts/vectors-v7.json'));
for (const [pid, name] of [[1,'mca128'],[2,'johnson128']]) {
  for (const [key,s] of Object.entries(fixtures[name])) {
    const {accepted,code}=replay(pid,s.depsHash,s.claimCount,s.whirProofHex);
    if (!accepted) throw Error(key+': '+code);
    console.log(name,key,accepted,code);
  }
}
