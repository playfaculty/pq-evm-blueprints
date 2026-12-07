from pathlib import Path
import json
D=Path(__file__).parent
log=(D/'observe.log').read_text();scan={}
for line in log.splitlines():
    if not line.startswith('  IDS '):continue
    _,prof,key,d,p,raw=line.split()
    ids=[int(raw[2+i:66+i],16) for i in range(0,len(raw)-2,64)]
    assert ids==sorted(set(ids)) and all(0<=x<2**int(d) for x in ids)
    scan[prof,key,int(p)-164]=(ids,int(d))
j=json.loads((D/'mainline/artifacts/vectors.json').read_text())
for (prof,key),_ in {(prof,key):1 for prof,key,_ in scan}.items():
    row=j[prof][key];b=bytearray.fromhex(row['whirProofHex'][2:])
    for (ps,k,off),(q,d) in scan.items():
        if k!=key or ps!=prof:continue
        n=int.from_bytes(b[off:off+2],'big');A=q[:];points={}
        start=off+2;i=0
        for h in range(d):
            P=set(A)
            for x in A:
                if (x^1) not in P:
                    points[h,x^1]=bytes(b[start+32*i:start+32*(i+1)]);i+=1
            A=sorted({x//2 for x in A})
        assert i==n
        rec=[]
        def visit(h,node,sel):
            if not h:return
            cut=(2*node+1)*2**(h-1)
            L=[k for k in sel if k<cut];R=[k for k in sel if k>=cut]
            if L:visit(h-1,2*node,L)
            if R:visit(h-1,2*node+1,R)
            if not L:rec.append(points.pop((h-1,2*node)))
            if not R:rec.append(points.pop((h-1,2*node+1)))
        visit(d,0,q);assert not points and len(rec)==n
        b[start:start+32*n]=b''.join(rec)
    row['whirProofHex']='0x'+b.hex()
(D/'mainlinedfs/artifacts/vectors.json').write_text(json.dumps(j))
p=D/'mainline/contracts/LeanPcs8288Verifier.sol';s=p.read_text()
a=s.index('            function verifyMultiproof(');b=s.index('            function foldCoset4(',a)
sort=s[a:s.index('                if gt(add(ptr, 2), endPtr)',a)].split('-> nextPtr, good {')[1]
y=(D/'selected.yul').read_text().replace('function verifyMultiproofSorted','function verifyMultiproof').replace('-> nextPtr, good {','-> nextPtr, good {'+sort).replace('mload(add(p,0x800))','mload(add(p,0xa00))')
(D/'mainlinedfs/contracts/LeanPcs8288Verifier.sol').write_text(s[:a]+y+s[b:])
