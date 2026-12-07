// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;
/// Execute the positive verifier and the matching funded pool spend in one transaction.
contract Forward {
    function settle(address verifier, bytes calldata proofCall, address pool, bytes calldata spendCall)
        external returns (bytes32 root) {
        (bool ok, bytes memory proofReturn) = verifier.call(proofCall);
        require(ok && abi.decode(proofReturn,(bool)));
        (bool spent, bytes memory spendReturn) = pool.call(spendCall);
        require(spent);
        return abi.decode(spendReturn,(bytes32));
    }
}
