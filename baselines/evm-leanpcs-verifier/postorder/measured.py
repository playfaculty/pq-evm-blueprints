"""Measure ordinary successful verifier calls on a fresh, isolated local Osaka EVM."""
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
import collections
import json
import os
import re
import socket
import subprocess
import time
import urllib.request

D=Path(__file__).resolve().parent

def digest(data):
    return sha256(data).hexdigest()

def word(i):
    return int(i).to_bytes(32,'big')

def encode(artifact,fixture,profile):
    proof=bytes.fromhex(fixture['whirProofHex'][2:])
    selector=artifact['methodIdentifiers']['verify8288BatchProfile(bytes32,uint32,uint8,bytes)']
    return bytes.fromhex(selector+fixture['depsHash'][2:])+word(fixture['claimCount'])+word(profile)+word(128)+word(len(proof))+proof+b'\0'*(-len(proof)%32)

@contextmanager
def local_chain():
    with socket.socket() as sock:
        sock.bind(('127.0.0.1',0))
        port=sock.getsockname()[1]
    proc=subprocess.Popen([os.getenv('ANVIL','anvil'),'--host','127.0.0.1','--port',str(port),'--silent','--accounts','1','--hardfork','osaka','--chain-id','7082833'],stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
    try:
        def call(method,params):
            body=json.dumps(dict(jsonrpc='2.0',id=1,method=method,params=params)).encode()
            req=urllib.request.Request('http://127.0.0.1:'+str(port),body,{'Content-Type':'application/json'})
            result=json.load(urllib.request.urlopen(req,timeout=10))
            if 'error' in result: raise RuntimeError(result['error'])
            return result['result']
        for _ in range(100):
            if proc.poll() is not None: raise RuntimeError(proc.stderr.read().decode())
            try:
                assert int(call('eth_chainId',[]),16)==7082833
                break
            except (ConnectionError, OSError): time.sleep(0.04)
        else: raise RuntimeError('local chain did not start')
        yield call
    finally:
        proc.terminate()
        proc.wait(timeout=5)

def tx(call,sender,data,to=None):
    args=dict(gas=hex(15_500_000),data=data)
    if to: args['to']=to
    args['from']=sender
    txhash=call('eth_sendTransaction',[args])
    for _ in range(100):
        receipt=call('eth_getTransactionReceipt',[txhash])
        if receipt is not None: break
        time.sleep(0.025)
    else: raise RuntimeError('local receipt timeout')
    assert int(receipt['status'],16)==1
    return receipt

def measure(name,path,report,call,histograms):
    base=D/name
    artifact=json.loads(next(base.glob('out/LeanPcs*.sol/*.json')).read_text())
    runtime=bytes.fromhex(artifact['deployedBytecode']['object'][2:])
    source=next(base.glob('contracts/LeanPcs*.sol')).read_bytes()
    fixture=(base/'artifacts'/path).read_bytes()
    vals=json.loads(fixture)
    logs={}
    pattern=r'MEASURE \w+ (\w+) ([\w-]+) bytes=(\d+) exec=(\d+) calldata=(\d+) sum=(\d+)'
    for prof,key,b,ex,cd,total in re.findall(pattern,(D/report).read_text()):
        logs[prof,key]=(int(b),int(ex),int(total))
    sender,=call('eth_accounts',[])
    receipt=tx(call,sender,artifact['bytecode']['object'])
    addr=receipt['contractAddress']
    assert bytes.fromhex(call('eth_getCode',[addr,'latest'])[2:]) == runtime
    rows=[]
    for (prof,key),(b,ex,total) in logs.items():
        row=vals[prof][key]
        data=encode(artifact,row,1 if prof=='mca128' else 2)
        assert len(data)==b and b*16+ex==total
        histograms[name,prof,key]=collections.Counter(data)
        zero=data.count(0); tokens=zero+4*(len(data)-zero)
        snap=call('evm_snapshot',[])
        assert int(call('eth_call',[{'from':sender,'to':addr,'data':'0x'+data.hex()},'latest']),16)==1
        used=int(tx(call,sender,'0x'+data.hex(),addr)['gasUsed'],16)
        assert call('evm_revert',[snap])
        rows.append(dict(profile=prof,key=key,claims=row['claimCount'],proofBytes=(len(row['whirProofHex'])-2)//2,
            proofSHA256=digest(bytes.fromhex(row['whirProofHex'][2:])),abiBytes=b,abiSHA256=digest(data),abiZeroBytes=zero,tokens=tokens,
            exactLengthFloor=21000+10*tokens,harnessExec=ex,harnessExecPlus16B=total,freshTxGasUsed=used))
    return dict(sourceSHA256=digest(source),runtimeSHA256=digest(runtime),runtimeBytes=len(runtime),fixtureSHA256=digest(fixture),rows=rows)

def main():
    manifest={}
    histograms={}
    with local_chain() as call:
        for variant,path,log in [('baseline','vectors-v7.json','baseline.log'),('variant','vectors-v7.json','review/v7-guarded.log'),
            ('mainline','vectors.json','mainline.log'),('mainlinedfs','vectors.json','review/mainline-guarded.log'),('v6','vectors-v4.json','v6.log')]:
            manifest[variant]=measure(variant,path,log,call,histograms)
    for a,b in [('baseline','variant'),('mainline','mainlinedfs')]:
        for old,new in zip(manifest[a]['rows'],manifest[b]['rows'],strict=True):
            assert histograms[a,old['profile'],old['key']]==histograms[b,new['profile'],new['key']]
            assert [old[k] for k in ('profile','key','abiBytes','abiZeroBytes','tokens')]==[new[k] for k in ('profile','key','abiBytes','abiZeroBytes','tokens')]
            assert old['harnessExec']-new['harnessExec']==old['freshTxGasUsed']-new['freshTxGasUsed']
    (D/'review/manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    for name,group in manifest.items():
        if name=='files': continue
        print(name,group['runtimeBytes'],group['runtimeSHA256'])
        for r in group['rows']:
            if r['profile']=='johnson128': print(r['key'],r['abiBytes'],r['abiZeroBytes'],r['freshTxGasUsed'])
if __name__=='__main__': main()
