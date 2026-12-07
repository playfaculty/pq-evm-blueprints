from measured import local_chain,tx,encode,digest,D
from collections import Counter
import json
result={}
histograms={}
with local_chain() as call:
    sender,=call('eth_accounts',[])
    for project,file in [('baseline','v7-honest-b1-original.json'),('variant','v7-honest-b1.json')]:
        bundle=json.loads(next((D/project).glob('out/LeanPcs*.sol/*.json')).read_text())
        fixture=json.loads((D/'review'/file).read_text())
        data=encode(bundle,fixture,2); proof=bytes.fromhex(fixture['whirProofHex'][2:])
        addr=tx(call,sender,bundle['bytecode']['object'])['contractAddress']
        args={'from':sender,'to':addr,'data':'0x'+data.hex()}
        assert int(call('eth_call',[args,'latest']),16)==1
        used=int(tx(call,sender,args['data'],addr)['gasUsed'],16)
        histograms[project]=Counter(data)
        zero=data.count(0); tokens=zero+4*(len(data)-zero)
        assert used>21000+10*tokens
        ex=used-21000-4*tokens
        result[project]=dict(claims=1,profile='johnson128',depsHash=fixture['depsHash'],proofSHA256=digest(proof),abiSHA256=digest(data),proofBytes=len(proof),abiBytes=len(data),abiZero=zero,freshTxGasUsed=used,standaloneExecution=ex,executionPlus16B=ex+len(data)*16)
assert histograms['baseline']==histograms['variant']
(D/'review/v7-honest-b1-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
