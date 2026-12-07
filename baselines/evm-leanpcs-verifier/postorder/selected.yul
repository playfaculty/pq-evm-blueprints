            function unaryNode(i, digest, addr) -> out {
                let side := shl(5,and(i,1))
                mstore(side,digest)
                mstore(xor(side,32),calldataload(addr))
                out := keccak256(0,64)
            }
            // The stack holds left roots of subtrees split by consecutive sorted queries.
            function verifyMultiproofSorted(root, depth, numQ, ptr, endPtr) -> nextPtr, good {
                if or(iszero(numQ), gt(add(ptr, 2), endPtr)) { leave }
                let sib := add(ptr, 2)
                let end := add(sib, shl(5, shr(240, calldataload(ptr))))
                if gt(end, endPtr) { leave }
                let sp := 0x1000
                mstore(sp, depth)
                let last := add(0x37e0, shl(5, numQ))
                if iszero(lt(mload(last),shl(depth,1))) { leave }
                for { let p := 0x3800 } lt(p, add(last,32)) { p := add(p,32) } {
                    let i := mload(p)
                    let hash := mload(add(p,0x800))
                    let to := depth
                    if lt(p,last) {
                      let nxt := mload(add(p,32))
                      if iszero(lt(i,nxt)) { leave }
                      to := sub(255,clz(xor(i,nxt)))
                    }
                    let h := 0
                    for {} 1 {} {
                        let cap := mload(sp)
                        if lt(to,cap) { cap := to }
                        let count := sub(cap,h)
                        for {} iszero(lt(count,8)) {count := sub(count,8)} {
                            hash := unaryNode(i,hash,sib)
                            hash := unaryNode(shr(1,i),hash,add(sib,32))
                            hash := unaryNode(shr(2,i),hash,add(sib,64))
                            hash := unaryNode(shr(3,i),hash,add(sib,96))
                            hash := unaryNode(shr(4,i),hash,add(sib,128))
                            hash := unaryNode(shr(5,i),hash,add(sib,160))
                            hash := unaryNode(shr(6,i),hash,add(sib,192))
                            hash := unaryNode(shr(7,i),hash,add(sib,224))
                            i := shr(8,i)
                            sib := add(sib,256)
                        }
                        if and(count,4) {
                            hash := unaryNode(i,hash,sib)
                            hash := unaryNode(shr(1,i),hash,add(sib,32))
                            hash := unaryNode(shr(2,i),hash,add(sib,64))
                            hash := unaryNode(shr(3,i),hash,add(sib,96))
                            i := shr(4,i)
                            sib := add(sib,128)
                        }
                        if and(count,2) {
                            hash := unaryNode(i,hash,sib)
                            hash := unaryNode(shr(1,i),hash,add(sib,32))
                            i := shr(2,i)
                            sib := add(sib,64)
                        }
                        if and(count,1) {
                            hash := unaryNode(i,hash,sib)
                            i := shr(1,i)
                            sib := add(sib,32)
                        }
                        h := cap
                        if eq(h,to) { break }
                        mstore(0,mload(add(sp,32)))
                        mstore(32,hash)
                        hash := keccak256(0,64)
                        i := shr(1,i)
                        h := add(h,1)
                        sp := sub(sp,64)
                    }
                    if eq(p,last) {
                        if or(iszero(eq(i,0)),or(iszero(eq(hash,root)),iszero(eq(sp,0x1000)))) { leave }
                    }
                    if lt(p,last) { sp := add(sp,64) mstore(sp,to) mstore(add(sp,32),hash) }
                }
                if iszero(eq(sib,end)) { leave }
                nextPtr := end
                good := 1
            }
