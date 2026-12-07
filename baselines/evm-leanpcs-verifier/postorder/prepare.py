"""Create separate canonical, V6 and V7 benchmark projects from the pinned originals."""
from hashlib import sha256
from pathlib import Path
import json
import shutil
import sys
import urllib.request

HERE=Path(__file__).resolve().parent
UP=HERE.parent
D=Path(sys.argv[1]).resolve()
D.mkdir(parents=True,exist_ok=True)
for target in ('baseline','variant','v6','mainline','mainlinedfs','observed','unit'):
    for sub in ('test','contracts','artifacts'):
        (D/target/sub).mkdir(parents=True,exist_ok=True)
    shutil.copy(UP/'foundry.toml',D/target/'foundry.toml')
(D/'review').mkdir(exist_ok=True)
(D/'src').mkdir(exist_ok=True)
pins=json.loads((HERE/'results/upstream.json').read_text())
for rec in pins:
    project=rec['project']; path=rec['file']; out=D/project/path
    if project=='mainline':
        data=urllib.request.urlopen(rec['url'],timeout=60).read()
    else: data=(UP/path).read_bytes()
    if sha256(data).hexdigest()!=rec['sha256']: raise ValueError(rec['url'])
    out.write_bytes(data)
# Keep the section separator used by the pinned bytecode builds.
(D/'selected.yul').write_text((HERE/'selected.yul').read_text()+'\n')
for name in ('traversal.mjs','reorder.mjs','confirm-encoding.mjs','workspace.mjs',
    'exhaustive.py','prove-order-test.mjs','make-main.py','gen-unit.py','new-b1.mjs','measured.py',
    'invert-b1.mjs','fresh-b1.py'):
    shutil.copy(HERE/name,D/name)
for name in ('koalabear5.mjs','soundness.mjs','whir-v4.mjs','whir-v4-helper.c'):
    shutil.copy(UP/'src'/name,D/'src'/name)
v7=D/'baseline/contracts/LeanPcs8288VerifierV7.sol'
s=v7.read_text(); a=s.index('            // Interleaved 64B pointer-strided multiproof')
b=s.index('            // ZERO-Fp5-mul Round-0',a)
(D/'variant/contracts'/v7.name).write_text(s[:a]+(D/'selected.yul').read_text()+'\n'+s[b:])
shutil.copy(D/'baseline/test/V7Gas.t.sol',D/'variant/test/V7Gas.t.sol')
for target,name,template in [('v6','V6Gas.t.sol','v6-test.sol'),
    ('mainline','V7Gas.t.sol','canonical-test.sol'),('mainlinedfs','V7Gas.t.sol','canonical-test.sol'),
    ('observed','V7Gas.t.sol','observed-test.sol'),('unit','TraversalBoundary.t.sol','boundary-test.sol')]:
    shutil.copy(HERE/'templates'/template,D/target/'test'/name)
f=D/'mainline/contracts/LeanPcs8288Verifier.sol'; s=f.read_text()
a=s.index('function verifyWhirOpeningPure(')
s=s[:a]+s[a:].replace('external pure returns (bool)','external returns (bool)',1).replace('internal pure returns (bool ok)','internal returns (bool ok)',1)
i=s.index('                if gt(add(ptr, 2), endPtr)',s.index('            function verifyMultiproof('))
(D/'observed/contracts'/f.name).write_text(s[:i]+'                log3(0x3800, shl(5,numQ), 0xda5f, depth, ptr)\n'+s[i:])
shutil.copy(D/'mainline/artifacts/vectors.json',D/'observed/artifacts/vectors.json')
old=(D/'src/whir-v4.mjs').read_text()
flag="let sp=0;"
assert old.count(flag)==1
(D/'src/capture.mjs').write_text(old.replace(flag,flag+' globalThis.record(depth,indices,pos-sibs.length,n);'))
a=old.index('        let active=indices.map((idx,i)=>({idx,h:hashes[i]}))')
b=old.index('\n      });',a)
new=old[:a]+(HERE/'templates/replay-section.js').read_text().rstrip()+old[b:]
a=new.index('function multiproof(tree,indices,depth)'); b=new.index('\nfunction proveInternal',a)
new=new[:a]+(HERE/'templates/prover-section.js').read_text()+'\n'+new[b:]
new="import {foldQueried} from '../traversal.mjs';\n"+new
(D/'src/whir-dfs.mjs').write_text(new)
a=new.index('        const recovered = foldQueried')
(D/'src/captureDfs.mjs').write_text(new[:a]+'        globalThis.record(depth, indices, pos-sibs.length, n);\n'+new[a:])
shutil.copy(HERE/'results/v7-honest-b1.json',D/'review/v7-honest-b1.json')
