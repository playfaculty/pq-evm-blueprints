// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

interface ILeanPcs8288Verifier {
    function verifiedDepsHash() external view returns (bytes32);
    function verifiedClaimCount() external view returns (uint256);
    function isClaimApproved(bytes32 claimHash) external view returns (bool);
    function verifiedProfileId() external view returns (uint8);
    function verifiedCommitmentRoot() external view returns (bytes32);
}

// Security credits (plain comment: solc NatSpec rejects inline `@handle` tokens as unknown tags):
//   #43 forged-`root0` / toy-profile pool drain -> reported by @DikaCream
//   #53 payout-recipient front-running           -> reported by @JspIIV

/// @title PqPrivacyPool8288
/// @notice Post-quantum 2-in-2-out commitment-nullifier privacy pool settled via EIP-8288 + leanPCS.
/// @dev Replaces pairing-based Groth16/PLONK SNARK verification with O(1)/batch-amortized
///      DepClaim96 membership verification against LeanPcs8288Verifier's tstore(0x8288) depsHash.
///      Because LeanPcs8288Verifier is a standalone WHIR PCS opening verifier (not an AIR verifier), every
///      spend additionally requires (#43, GitHub DikaCream):
///        - `verifier.verifiedProfileId() >= 1` (>= 128-bit MCA/Johnson profile), and
///        - `verifier.verifiedCommitmentRoot() == expectedCommitmentRoot` (pinned Round-0 table root).
///      The payout recipient is bound into the DepClaim96 `preimageHash` so a copied spend cannot be
///      redirected to another `feeRecipient` / `msg.sender` (#53, GitHub JspIIV).
///      NOTE: `expectedCommitmentRoot` pins ONE committed table. With the current leanPCS witness layout the
///      table depends on the batch claims, so a production pool must instead pin a circuit/AIR-level
///      commitment that constrains the table; this immutable is the minimal binding the baseline supports.
contract PqPrivacyPool8288 {
    uint32 public constant MODE_TAG_PRIVACY_SPEND = 0x00000004;
    uint256 public constant TREE_DEPTH = 20;

    ILeanPcs8288Verifier public immutable verifier;
    bytes32 public immutable privacyCircuitVkHash;
    /// @notice Pinned Round-0 WHIR table Merkle root every approving batch must commit to (#43).
    bytes32 public immutable expectedCommitmentRoot;

    uint256 public nextLeafIndex;
    uint64 public currentEpoch;
    bytes32 public currentRoot;
    uint256 public totalPoolBalance;

    bytes32[TREE_DEPTH] private peaks;
    // Keep the published mapping slot positions after the branch and zero arrays.
    bytes32[TREE_DEPTH] private reservedZeroSlots;

    mapping(bytes32 => uint64) public historicalRoots; // root => epoch (0 = unknown)
    mapping(bytes32 => bool) public nullifiers;
    mapping(uint256 => uint256) public depositedAmountByIndex;

    error ZeroDeposit();
    error InvalidMerkleRoot();
    error DuplicateNullifierInput();
    error NullifierAlreadySpent();
    error InsufficientPoolBalance();
    error ClaimNotApproved();
    error InvalidBatchWitness();
    error TreeFull();
    error TransferFailed();
    error InsufficientSoundnessProfile();
    error InvalidCommitmentRoot();
    error ZeroCommitmentRoot();

    event Deposit(bytes32 indexed commitment, uint256 indexed leafIndex, uint256 amount, bytes32 newRoot, uint64 epoch);
    event Spend2In2Out(
        bytes32 indexed merkleRoot,
        bytes32 nf0,
        bytes32 nf1,
        bytes32 cm0,
        bytes32 cm1,
        uint256 feeValue,
        bytes32 newRoot,
        uint64 newEpoch
    );

    constructor(address _verifier, bytes32 _privacyCircuitVkHash, bytes32 _expectedCommitmentRoot) {
        if (_expectedCommitmentRoot == bytes32(0)) revert ZeroCommitmentRoot();
        verifier = ILeanPcs8288Verifier(_verifier);
        privacyCircuitVkHash = _privacyCircuitVkHash;
        expectedCommitmentRoot = _expectedCommitmentRoot;

        bytes32 z = bytes32(0);
        for (uint256 i = 0; i < TREE_DEPTH; i++) {
            peaks[i] = z;
            z = _hashPair(z, z);
        }
        currentRoot = z;
        currentEpoch = 1;
        historicalRoots[z] = 1;
    }

    function _hashPair(bytes32 left, bytes32 right) internal pure returns (bytes32 h) {
        assembly ("memory-safe") {
            mstore(0x00, left)
            mstore(0x20, right)
            h := keccak256(0x00, 0x40)
        }
    }


    function _emptyAt(uint256 i) private pure returns (bytes32 value) {
        assembly {
            switch i
            case 0 { value := 0x0000000000000000000000000000000000000000000000000000000000000000 }
            case 1 { value := 0xad3228b676f7d3cd4284a5443f17f1962b36e491b30a40b2405849e597ba5fb5 }
            case 2 { value := 0xb4c11951957c6f8f642c4af61cd6b24640fec6dc7fc607ee8206a99e92410d30 }
            case 3 { value := 0x21ddb9a356815c3fac1026b6dec5df3124afbadb485c9ba5a3e3398a04b7ba85 }
            case 4 { value := 0xe58769b32a1beaf1ea27375a44095a0d1fb664ce2dd358e7fcbfb78c26a19344 }
            case 5 { value := 0x0eb01ebfc9ed27500cd4dfc979272d1f0913cc9f66540d7e8005811109e1cf2d }
            case 6 { value := 0x887c22bd8750d34016ac3c66b5ff102dacdd73f6b014e710b51e8022af9a1968 }
            case 7 { value := 0xffd70157e48063fc33c97a050f7f640233bf646cc98d9524c6b92bcf3ab56f83 }
            case 8 { value := 0x9867cc5f7f196b93bae1e27e6320742445d290f2263827498b54fec539f756af }
            case 9 { value := 0xcefad4e508c098b9a7e1d8feb19955fb02ba9675585078710969d3440f5054e0 }
            case 10 { value := 0xf9dc3e7fe016e050eff260334f18a5d4fe391d82092319f5964f2e2eb7c1c3a5 }
            case 11 { value := 0xf8b13a49e282f609c317a833fb8d976d11517c571d1221a265d25af778ecf892 }
            case 12 { value := 0x3490c6ceeb450aecdc82e28293031d10c7d73bf85e57bf041a97360aa2c5d99c }
            case 13 { value := 0xc1df82d9c4b87413eae2ef048f94b4d3554cea73d92b0f7af96e0271c691e2bb }
            case 14 { value := 0x5c67add7c6caf302256adedf7ab114da0acfe870d449a3a489f781d659e8becc }
            case 15 { value := 0xda7bce9f4e8618b6bd2f4132ce798cdc7a60e7e1460a7299e3c6342a579626d2 }
            case 16 { value := 0x2733e50f526ec2fa19a22b31e8ed50f23cd1fdf94c9154ed3a7609a2f1ff981f }
            case 17 { value := 0xe1d3b5c807b281e4683cc6d6315cf95b9ade8641defcb32372f1c126e398ef7a }
            case 18 { value := 0x5a2dce0a8a7f68bb74560f8f71837c2c2ebbcbf7fffb42ae1896f13f7c7479a0 }
            case 19 { value := 0xb46a28b6f55540f89444f63de0378e3d121be09e06cc9ded1c20e65876d36aa0 }
        }
    }

    /// @notice Deterministic empty-subtree roots exposed by the original fixed array.
    function zeros(uint256 i) external view returns (bytes32) {
        if (i >= TREE_DEPTH) assembly { revert(0, 0) }
        return _emptyAt(i);
    }

    /// Reproduce the eager cache's public entry, including an incomplete left subtree.
    function filledSubtrees(uint256 i) public view returns (bytes32) {
        if (i >= TREE_DEPTH) assembly { revert(0, 0) }
        uint256 n = nextLeafIndex;
        uint256 mask = uint256(1) << i;
        if (n & mask != 0 || (n & (mask - 1)) == 0) return peaks[i];
        bytes32 h;
        for (uint256 j; j < i; ++j) {
            h = n & 1 != 0 ? _hashPair(peaks[j], h) : _hashPair(h, _emptyAt(j));
            n >>= 1;
        }
        return h;
    }

    /// Store the newly complete left sibling once. The caller can defer the root on a two-leaf spend.
    function _append(uint256 index, bytes32 node, bool needRoot) private returns (bytes32) {
        uint256 i;
        while (i < TREE_DEPTH && index & 1 != 0) {
            node = _hashPair(peaks[i], node);
            index >>= 1;
            ++i;
        }
        if (i == TREE_DEPTH) return node;
        peaks[i] = node;
        if (!needRoot) return 0;
        node = _hashPair(node, _emptyAt(i));
        for (++i; i < TREE_DEPTH; ++i) {
            index >>= 1;
            node = index & 1 != 0 ? _hashPair(peaks[i], node) : _hashPair(node, _emptyAt(i));
        }
        return node;
    }

    function _insertLeaf(bytes32 leaf) internal returns (uint256 idx, bytes32 newRoot) {
        idx = nextLeafIndex;
        if (idx >= (1 << TREE_DEPTH)) revert TreeFull();
        nextLeafIndex = idx + 1;
        return (idx, _append(idx, leaf, true));
    }

    /// @notice Deposits ETH into the post-quantum privacy pool and inserts a note commitment.
    function deposit(bytes32 commitment) external payable returns (uint256 leafIndex, bytes32 newRoot) {
        if (msg.value == 0) revert ZeroDeposit();
        totalPoolBalance += msg.value;

        (leafIndex, newRoot) = _insertLeaf(commitment);
        depositedAmountByIndex[leafIndex] = msg.value;
        currentRoot = newRoot;
        currentEpoch += 1;
        historicalRoots[newRoot] = currentEpoch;

        emit Deposit(commitment, leafIndex, msg.value, newRoot, currentEpoch);
    }

    /// @notice Constructs the canonical 96-byte DepClaim96 record for a 2-in-2-out privacy spend.
    /// @dev `preimageHash = keccak256(merkleRoot || nf0 || nf1 || cm0 || cm1 || uint256 feeValue || address recipient)`
    ///      binds the resolved payout recipient (#53, GitHub JspIIV); DepClaim96 stays exactly 96 bytes.
    function encodeSpendDepClaim96(
        bytes32 merkleRoot,
        bytes32 nf0,
        bytes32 nf1,
        bytes32 cm0,
        bytes32 cm1,
        uint256 feeValue,
        uint64 epoch,
        address recipient
    ) public view returns (bytes memory claim96) {
        bytes32 preimageHash = keccak256(
            abi.encodePacked(merkleRoot, nf0, nf1, cm0, cm1, feeValue, recipient)
        );
        claim96 = abi.encodePacked(
            privacyCircuitVkHash,
            address(this),
            MODE_TAG_PRIVACY_SPEND,
            preimageHash,
            epoch
        );
    }

    /// @notice Settles a post-quantum 2-in-2-out joinsplit spend verified against EIP-8288 depsHash.
    /// @dev The payout recipient (`feeRecipient`, or `msg.sender` when zero) is resolved BEFORE the claim is
    ///      encoded and is part of the approved claim (#53). Both approval branches require a >= 128-bit
    ///      profile and the pinned `expectedCommitmentRoot` (#43).
    function spend2In2Out(
        bytes32 merkleRoot,
        bytes32 nf0,
        bytes32 nf1,
        bytes32 cm0,
        bytes32 cm1,
        uint256 feeValue,
        uint64 epoch,
        address payable feeRecipient,
        bool useDirectWitness,
        bytes calldata batchPrefix,
        bytes calldata batchSuffix
    ) external returns (bytes32 newRoot) {
        uint64 rootEpoch = historicalRoots[merkleRoot];
        if (rootEpoch == 0 || rootEpoch != epoch) revert InvalidMerkleRoot();
        if (nf0 == nf1) revert DuplicateNullifierInput();
        if (nullifiers[nf0] || nullifiers[nf1]) revert NullifierAlreadySpent();
        if (feeValue > totalPoolBalance) revert InsufficientPoolBalance();

        // #53: resolve and bind the payout recipient before computing the claim.
        address payable recipient = feeRecipient == address(0) ? payable(msg.sender) : feeRecipient;

        bytes memory claim96 = encodeSpendDepClaim96(
            merkleRoot,
            nf0,
            nf1,
            cm0,
            cm1,
            feeValue,
            epoch,
            recipient
        );

        // #43: reject sub-128-bit profiles and batches that did not commit to the pinned table root.
        if (verifier.verifiedProfileId() < 1) revert InsufficientSoundnessProfile();
        if (verifier.verifiedCommitmentRoot() != expectedCommitmentRoot) revert InvalidCommitmentRoot();

        if (useDirectWitness || batchPrefix.length > 0 || batchSuffix.length > 0) {
            if (batchPrefix.length % 96 != 0 || batchSuffix.length % 96 != 0) {
                revert InvalidBatchWitness();
            }
            bytes32 approvedDeps = verifier.verifiedDepsHash();
            uint256 approvedCount = verifier.verifiedClaimCount();
            if (approvedDeps == bytes32(0)) revert ClaimNotApproved();
            if ((batchPrefix.length + 96 + batchSuffix.length) / 96 != approvedCount) {
                revert InvalidBatchWitness();
            }
            bytes32 computedDeps = keccak256(bytes.concat(batchPrefix, claim96, batchSuffix));
            if (computedDeps != approvedDeps) revert ClaimNotApproved();
        } else {
            if (!verifier.isClaimApproved(keccak256(claim96))) revert ClaimNotApproved();
        }

        // Record nullifiers & update pool state
        nullifiers[nf0] = true;
        nullifiers[nf1] = true;
        totalPoolBalance -= feeValue;

        uint256 index = nextLeafIndex;
        if (index > (1 << TREE_DEPTH) - 2) revert TreeFull();
        nextLeafIndex = index + 2;
        _append(index, cm0, false);
        newRoot = _append(index + 1, cm1, true);
        currentRoot = newRoot;
        currentEpoch += 1;
        historicalRoots[newRoot] = currentEpoch;

        if (feeValue > 0) {
            (bool sent, ) = recipient.call{value: feeValue}("");
            if (!sent) revert TransferFailed();
        }

        emit Spend2In2Out(merkleRoot, nf0, nf1, cm0, cm1, feeValue, newRoot, currentEpoch);
    }
}
