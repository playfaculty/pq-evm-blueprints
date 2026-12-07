# Guarded postorder WHIR verifier

The two V7 Johnson fixtures at 64 claims save 110,231 and 109,172 gas in the verifier. A fresh V7 one-claim Johnson opening saves 109,449 gas. All three proofs use four rounds, 30-bit per-round grinding and the public V7 query schedules. The one-claim fixture is a standalone PCS opening for a deterministic benchmark statement.

| V7 Johnson fixture | ABI bytes | Original execution | Postorder execution | Original fresh transaction | Postorder fresh transaction |
|---|---:|---:|---:|---:|---:|
| 1 claim, new wide prover fixture | 63,460 | 1,901,021 | 1,791,572 | 2,918,289 | 2,808,840 |
| 64 claims, original fixture | 63,812 | 1,903,865 | 1,793,634 | 2,926,741 | 2,816,510 |
| 64 claims, second original fixture | 63,524 | 1,901,576 | 1,792,404 | 2,919,880 | 2,810,708 |

The implementation uses a new verifier deployment and version-specific proof stream. It emits the absent sibling after the queried child, including a unary node whose absent child is on the left. Actual left/right orientation is retained when hashing. At a split, the verifier saves one left-child root and its height. The highest differing bit of consecutive ascending query indices gives the height at which the current left child finishes. The final query resumes every outstanding left subtree and finishes at the public root. Nonempty, ascending, distinct and in-range indices and exact sibling-section consumption are checked. The verifier keeps the existing query positions, Merkle roots, leaf payloads, 16-bit count and 32-byte digest widths. V7's deployed runtime grows from 22,083 to 22,751 bytes.

The results directory contains source, fixture and runtime SHA-256 hashes. The mainline comparison covers both profiles on all five published claim counts at revision ac780403a2f0ab10934b9eeff24bc1e72cc19bda. Its one-claim Johnson verifier uses 9,330,575 execution gas before the change and 9,048,029 after. The two original V6 Johnson fixtures use 2,896,795 and 2,889,141 execution gas under their own schedule. The V7 transaction receives exactly the same byte histogram under either permutation, including zero bytes. A fresh Anvil Osaka chain with a newly deployed verifier supplies the transaction receipts. Foundry's lastCallGas and the execution-plus-16-times-calldata-size convention reproduce the original record. All these measurements concern verifier calls. The pinned privacy-spend fixture uses MCA and a different statement.

## Replay

From the repository root, the following command uses Python 3, Node.js, Git, Foundry/Anvil 1.7.1 and solc 0.8.37 f401782d. The script checks the pinned bytes, builds separate verifier projects with Osaka, via-IR and 3,000 optimizer runs, and compares all saved outputs and bytecode hashes. Set FORGE, ANVIL and SOLC to absolute executable paths when they are outside PATH. The optional argument is a scratch output directory.

    bash baselines/evm-leanpcs-verifier/postorder/replay.sh /tmp/whir-postorder

The script uses the original clean V7 prover in a separate module for the old wire. It generates the new prover and verifier from their pinned originals in the scratch directory. For canonical proofs it logs the original transcript's public indices once to transcode the sibling sections, then benchmarks the uninstrumented verifier. Only authenticated 32-byte sibling words are permuted.

To independently generate the included fresh one-claim Johnson fixture, run the following in the prepared scratch directory with an OpenMP-capable C compiler on PATH. The prover uses its original deterministic hash search. The benchmark statement is the Keccak hash of the UTF-8 string V7-WHIR-postorder-positive-one-claim-benchmark. The archived fixture permits replay without repeating grinding.

    OMP_NUM_THREADS=1 OMP_THREAD_LIMIT=1 node new-b1.mjs
    node invert-b1.mjs
    python3 fresh-b1.py

The EVM boundary harness embeds the same selected Yul and checks all 274 nonempty query sets at depths through three, three depth-four shapes, a repeated-digest tree, index guards and section lengths. The separate symbolic evaluator compares every one of the 65,809 nonempty query sets through depth four and 1,600 seeded larger trees, with explicit ordered child labels. A separate Node oracle recovers the prover's postorder helper sequence by sorting the parent interval right endpoints.

Source-level workspace counts exclude hash scratch. For the two 64-claim V7 Johnson traces, original parent-array and sentinel writes total 3,279 and 3,261; postorder-stack writes total 230 for both. The level counts and sibling count for every round appear in results/workspace-stores.json.

The old verifier, prover and fixtures originate from the credited V7 record. The postorder format is specific to this benchmark. Nervos sparse-merkle-tree already uses the adjacent-key fork height and a pending stack in its sparse-tree bytecode compiler. EIP-8364 specifies a descriptor-driven compact traversal. The V7 implementation derives its control flow from the public queries and consumes ordinary full sibling digests. [Nervos sparse-merkle-tree v0.6.1](https://github.com/nervosnetwork/sparse-merkle-tree/blob/ad555350c866b2265d87d2d7fbd146fbc918bfe5/src/merkle_proof.rs). [Original V7 record](https://github.com/MuncleUscles/pq-evm-blueprints/pull/125), [EIP-8364](https://eips.ethereum.org/EIPS/eip-8364)

The upstream parameter calculator can be run from the verifier directory with `node src/soundness.mjs`. It reports 128.07 Johnson bits for V7 Johnson and 128.08 MCA bits for V7 MCA under its stated model. The traversal changes helper serialization while keeping the commitment transcript and parameter schedules. Cryptographic security and whole-withdrawal gas require additional analysis.

Three supplementary Lean files in `postorder/lean` give a tree presentation of the query guards, wire conversion, and exact workspace identity including the register-only tail. From the mathlib project pinned by the challenge (Lean 4.36), replay them with the standard mathlib search path plus that directory, in order Traversal, Wire and Workspace. The separately submitted formal artifact proves the sharp profile maximum and the round-trip/root theorem for indexed heap positions.
