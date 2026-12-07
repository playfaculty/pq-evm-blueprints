from pathlib import Path
D=Path(__file__).parent
head='''// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.37;
contract TraversalCheck {
    function check(bytes32 expectedRoot, uint treeDepth, uint[] calldata indices, bytes32[] calldata leaves,
          bytes calldata proof) external pure returns (bool result) {
        if (indices.length != leaves.length || indices.length > 64 || treeDepth > 20) return false;
        assembly {
'''
tail='''
            calldatacopy(0x3800, indices.offset, mul(indices.length, 32))
            calldatacopy(0x4000, leaves.offset, mul(leaves.length, 32))
            let end := add(proof.offset, proof.length)
            let next, good := verifyMultiproofSorted(expectedRoot, treeDepth, indices.length, proof.offset, end)
            result := and(good, eq(next,end))
        }
    }
}
'''
(D/'unit/contracts/TraversalCheck.sol').write_text(head+(D/'selected.yul').read_text()+tail)
