# A carry frontier for PqPrivacyPool8288

This pool stores one completed left subtree per append, skipping the last write when the tree fills. The two-output spend computes only its final root. The public `filledSubtrees(i)` getter also reproduces partially filled and stale values from the original pool. At a partly filled left subtree the getter constructs the padded root from the lower carry registers. Twenty precomputed Keccak empty-subtree constants serve internal hash operations. The constructor initializes the stored peaks from the Keccak recurrence. The bounds-checked public `zeros(i)` getter reads the same deterministic code table as the update loop. The historical root and nullifier mappings retain their original storage-slot offsets.

## Reproduce the measurements

Run from this directory with Python 3.12+, solc 0.8.37 (f401782d) and Foundry Anvil 1.7.1. Set `SOLC` and `ANVIL` when the binaries are outside PATH. Both scripts start isolated local chains. All Solidity builds use Osaka, via-IR and 3,000 optimizer runs. Both pool versions compile under the same source name.

```sh
python3 replay.py --output /tmp/carry-receipts.json
diff -u receipts.json /tmp/carry-receipts.json
python3 boundaries.py
```

`--quick` runs only the first two-deposit withdrawal with each verifier. At the actual depth of 20, both getters on both compiled pools are checked for identical empty revert payloads at indices 20, 21 and 2^256−1. The full sweep repeats the withdrawal from successive snapshots at indices 2 through 67 using the same funded historical root. Each transaction authenticates one 96-byte reference-pool claim using the four-round V7 Johnson profile, then calls `spend2In2Out` in that transaction. The replay checks the recipient's seven-wei payout after the transaction fee, both nullifiers, public frontier and zero values, old and new root epochs, deposited amounts, and matching event digests. The initial pool balance is 26 wei from two successful deposits. The supplied proof commits to a deterministic benchmark table under the reference pool's configured table-root pin. A production privacy circuit would have to constrain that table.

| Verifier order | Eager pool | Carry pool | Saved |
| --- | ---: | ---: | ---: |
| Original V7 from PR 125 | 3,221,277 | 3,095,911 | 125,366 |
| Postorder V7 from PR 251 | 3,109,505 | 2,984,139 | 125,366 |

In each row the two calls have identical 64,868-byte transaction input, including the 64,016-byte proof. Across 66 postorder withdrawal positions, savings range from 96,358 at index 62 to 129,582 at index 3. Across 67 individual deposit positions, savings range from 88,085 to 131,046 gas. Public cache reads trade storage writes for recomputation. At index 63 the cold transaction calling `filledSubtrees(19)` costs 45,353 gas versus 23,828 before. Deployed runtime grows from 4,035 to 5,898 bytes, and pool deployment falls from 1,835,155 to 1,816,013 gas. The raw branch-storage representation changes.

For comparison with the challenge’s flat 16 gas per calldata byte, the postorder receipts are above the EIP-7623 floor of 2,555,090. Removing the 1,034,636 ordinary transaction intrinsic gas gives net execution of 2,074,869 and 1,949,503 respectively. Adding 16 times the full ABI length gives 3,112,757 and 2,987,391. The original V7 row gives 3,224,529 and 3,099,163 on the same convention.

The verifier, claim format, selectors, and Merkle compression are identical across the two pool versions in each row. The level-order and postorder fixtures have separate wire encodings. `boundaries.py` drives zero and repeated leaves through all capacities at depths one through five, comparing every public cell, final roots, full-tree errors and out-of-range getter responses.

## Formal statement

The assembled Lean 4.36 source is in `lean/Candidate.lean`. It includes the credited PR 42 bundle and a proof of `PoolCarry.result`. For any hash operation, admissible starting index and nonempty consecutive batch, the sparse and eager computations return the same root and every observable in-range cache value. Given the reference insertion invariant and an empty future suffix, this equals the full-tree root after overwriting the leaves. The number of writes at level i over m leaves starting at n is

```text
floor((n + m + 2^i) / (2 · 2^i)) − floor((n + 2^i) / (2 · 2^i)).
```

The trace-independent formula counts assignments at the carry levels shared by the implementation model. Ethereum storage costs depend on the input and original and new slot values. Receipt measurements use the specified compiler, contracts, proof and fork. The 600,000-gas target remains open.

[Reference pool](https://github.com/MuncleUscles/pq-evm-blueprints/blob/ac780403a2f0ab10934b9eeff24bc1e72cc19bda/baselines/evm-leanpcs-verifier/contracts/PqPrivacyPool8288.sol) · [PR 42 insertion proof](https://github.com/MuncleUscles/pq-evm-blueprints/pull/42) · [Original V7](https://github.com/MuncleUscles/pq-evm-blueprints/pull/125) · [Postorder V7](https://github.com/MuncleUscles/pq-evm-blueprints/pull/251) · [Ethereum deposit-contract verification and early termination](https://daejunpark.github.io/papers/deposit.pdf) · [Tornado Cash public filled-subtree cache](https://github.com/tornadocash/tornado-core/blob/master/contracts/MerkleTreeWithHistory.sol).
