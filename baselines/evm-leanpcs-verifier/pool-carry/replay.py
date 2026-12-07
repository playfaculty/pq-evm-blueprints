"""Reproduce funded pool transactions in isolated Osaka chains using the published fixtures."""
import argparse
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import subprocess
import time
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'postorder'))
from measured import encode, local_chain, tx, word

CLAIM = json.loads((HERE / 'fixtures/claim.json').read_text())
POOL = 'PqPrivacyPool8288'
V7 = 'LeanPcs8288VerifierV7'
DEPOSIT = 'deposit(bytes32)'
BRANCH = 'filledSubtrees(uint256)'
CLAIM96 = 'encodeSpendDepClaim96(bytes32,bytes32,bytes32,bytes32,bytes32,uint256,uint64,address)'
SPEND = 'spend2In2Out(bytes32,bytes32,bytes32,bytes32,bytes32,uint256,uint64,address,bool,bytes,bytes)'


def digest(data):
    return sha256(data).hexdigest()


def w(value):
    return word(int(value, 16) if isinstance(value, str) else value)


def dyn(data):
    return word(len(data)) + data + bytes(-len(data) % 32)


def build(name, source):
    path = f'contracts/{name}.sol'
    fields = ['evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.methodIdentifiers']
    inp = {'language': 'Solidity', 'sources': {path: {'content': source}}, 'settings': {
        'viaIR': True, 'evmVersion': 'osaka', 'optimizer': {'enabled': True, 'runs': 3000},
        'outputSelection': {'*': {name: fields}}}}
    proc = subprocess.run([os.getenv('SOLC', 'solc'), '--standard-json'], input=json.dumps(inp),
                          capture_output=True, text=True, check=True)
    out = json.loads(proc.stdout)
    for diagnostic in out.get('errors', []):
        if diagnostic['severity'] == 'error':
            raise ValueError(diagnostic['formattedMessage'])
    return out['contracts'][path][name]['evm']


def call_data(art, sig, *args):
    return bytes.fromhex(art['methodIdentifiers'][sig]) + b''.join(map(w, args))


def get(call, addr, data):
    return bytes.fromhex(call('eth_call', [{'to': addr, 'data': '0x' + data.hex()}, 'latest'])[2:])


def revert_data(call, sender, addr, data, amount=0):
    arg = {'from': sender, 'to': addr, 'value': hex(amount), 'data':'0x'+data.hex()}
    try:
        call('eth_call', [arg, 'latest'])
    except RuntimeError as exc:
        error = exc.args[0]
        assert 'revert' in error['message'].lower(), error
        return error['data']
    raise AssertionError('expected a revert')


def balance(call, addr):
    return int(call('eth_getBalance', [addr, 'latest']), 16)


def pay(call, sender, addr, data, value=0):
    arg = {'from': sender, 'to': addr, 'data': '0x' + data.hex(),
           'gas': hex(15_500_000), 'value': hex(value)}
    ident = call('eth_sendTransaction', [arg])
    for _ in range(100):
        receipt = call('eth_getTransactionReceipt', [ident])
        if receipt is not None:
            break
        time.sleep(0.025)
    assert receipt is not None and int(receipt['status'], 16) == 1, receipt
    return receipt


def state(call, addr, art):
    def field(sig, *args):
        return get(call, addr, call_data(art, sig, *args)).hex()
    roots = [field(sig + '()') for sig in ('currentRoot', 'currentEpoch', 'nextLeafIndex', 'totalPoolBalance')]
    return roots + [field(BRANCH, i) for i in range(20)] + [field('zeros(uint256)', i) for i in range(20)]


def trial(verifier, pool, relay, fixture, last):
    with local_chain() as call:
        sender, = call('eth_accounts', [])
        assert sender == CLAIM['sender'] == CLAIM['recipient']
        def deploy(art, args=b''):
            return tx(call, sender, '0x' + art['bytecode']['object'] + args.hex())
        v = deploy(verifier)['contractAddress']
        root0 = fixture['whirProofHex'][:66]
        created = deploy(pool, w(v) + w(CLAIM['vk']) + w(root0))
        dest = created['contractAddress']
        assert dest == CLAIM['pool']
        bounds = {f'{sig}/{n}': revert_data(call, sender, dest, call_data(pool, sig, n))
                  for sig in (BRANCH, 'zeros(uint256)') for n in (20, 21, 2**256-1)}
        assert set(bounds.values()) == {'0x'}, bounds
        proxy = deploy(relay)['contractAddress']
        fixture = dict(fixture)
        assert fixture['depsHash'] == CLAIM['depsHash'] and fixture['claimCount'] == 1
        verify = encode(verifier, fixture, 2)
        args = [CLAIM['root'], *CLAIM['nf'], *CLAIM['cm'], CLAIM['fee'], CLAIM['epoch'], sender]
        record = get(call, dest, call_data(pool, CLAIM96, *args))
        assert record[64:160].hex() == CLAIM['claim96'][2:]
        spend = call_data(pool, SPEND, *args, 1, 352, 384, 0, 0)
        data = (call_data(relay, 'settle(address,bytes,address,bytes)', v, 128, dest, 128 + len(dyn(verify)))
                + dyn(verify) + dyn(spend))
        deposits, spends, access = [], [], []
        def read(sig, *args):
            return int.from_bytes(get(call, dest, call_data(pool, sig, *args)))
        for n in range(last + 1):
            if n >= 2:
                assert read('historicalRoots(bytes32)', CLAIM['root']) == CLAIM['epoch']
                assert all(read('nullifiers(bytes32)', nf) == 0 for nf in CLAIM['nf'])
                snap = call('evm_snapshot', [])
                before, owner_before = balance(call, dest), balance(call, sender)
                receipt = pay(call, sender, proxy, data)
                gas = int(receipt['gasUsed'], 16)
                assert before - balance(call, dest) == CLAIM['fee']
                assert balance(call, sender) + gas * int(receipt['effectiveGasPrice'], 16) == owner_before + CLAIM['fee']
                final = state(call, dest, pool)
                assert [int(x, 16) for x in final[1:4]] == [n+2, n+2, n*13-CLAIM['fee']]
                assert read('historicalRoots(bytes32)', int(final[0], 16)) == n+2
                assert all(read('nullifiers(bytes32)', nf) == 1 for nf in CLAIM['nf'])
                events = [[e[k] for k in ('address', 'topics', 'data')] for e in receipt['logs']]
                spends.append(dict(n=n, gas=gas, publicState=digest(bytes.fromhex(''.join(final))),
                                   logs=digest(json.dumps(events, separators=(',', ':')).encode())))
                assert call('evm_revert', [snap])
            if n in (2, 3, 31, 32, 63, 64):
                snap = call('evm_snapshot', [])
                read_receipt = pay(call, sender, dest, call_data(pool, BRANCH, 19))
                access.append([n, int(read_receipt['gasUsed'], 16)])
                assert call('evm_revert', [snap])
            if n < last:
                cm = CLAIM['commitments'][n] if n < 2 else '0x'+digest(str(n).encode())
                receipt = pay(call, sender, dest, call_data(pool, DEPOSIT, cm), 13)
                values = state(call, dest, pool)
                assert read('depositedAmountByIndex(uint256)', n) == 13
                if n == 1:
                    assert '0x'+values[0] == CLAIM['root']
                deposits.append([int(receipt['gasUsed'], 16), digest(bytes.fromhex(''.join(values)))])
        return dict(poolRuntimeBytes=len(pool['deployedBytecode']['object'])//2,
                    deploymentGas=int(created['gasUsed'], 16), getter19=access, outOfRange=bounds,
                    proofBytes=(len(fixture['whirProofHex'])-2)//2,
                    calldataBytes=len(data), calldataZeroBytes=data.count(0), calldataSHA256=digest(data),
                    deposits=deposits, spends=spends)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true', help='test only the first funded withdrawal per verifier')
    parser.add_argument('--output', type=Path, required=True)
    options = parser.parse_args()
    original = (HERE.parent / 'contracts' / f'{POOL}.sol').read_text()
    assert digest(original.encode()) == '7080dab384e02e4b2c6aba5b941061a827cc7a3ac0deb51ad72860927fa1cbe2'
    pools = [build(POOL, s) for s in [original, (HERE / f'{POOL}.sol').read_text()]]
    assert len(pools[0]['methodIdentifiers']) == 17 and pools[0]['methodIdentifiers'] == pools[1]['methodIdentifiers']
    relay = build('Forward', (HERE / 'Forward.sol').read_text())
    level = (HERE.parent / 'contracts' / f'{V7}.sol').read_text()
    assert digest(level.encode()) == 'f68b8d52b138d997a168d0105dc41b678df3806974ed4ab45da67da8f5430364'
    start = level.index('            // Interleaved 64B pointer-strided multiproof')
    end = level.index('            // ZERO-Fp5-mul Round-0', start)
    post = level[:start] + (HERE.parent/'postorder/selected.yul').read_text() + '\n\n' + level[end:]
    assert digest(post.encode()) == '560c4c57c9d441778c31876cfffe197e24ed7c71f388647abb6bfab135a065e6'
    report = {}
    for order, source in [('level-order', level), ('postorder', post)]:
        fixture = json.loads(gzip.decompress((HERE/'fixtures'/f'{order}.json.gz').read_bytes()))
        art = build(V7, source)
        stop = 2 if options.quick or order == 'level-order' else 67
        old, new = [trial(art, pool, relay, fixture, stop) for pool in pools]
        for key in ('proofBytes', 'calldataBytes', 'calldataZeroBytes', 'calldataSHA256'):
            assert old[key] == new[key]
        assert all(x[1] == y[1] for x, y in zip(old['deposits'], new['deposits'], strict=True))
        savings = []
        for a, b in zip(old['spends'], new['spends'], strict=True):
            assert all(a[k] == b[k] for k in ('n', 'publicState', 'logs'))
            savings.append(a['gas']-b['gas'])
        report[order] = dict(eager=old, carry=new)
        print(order, 'withdrawal at n=2', old['spends'][0]['gas'], new['spends'][0]['gas'],
              'savings across', len(savings), 'states', min(savings), max(savings))
    options.output.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
