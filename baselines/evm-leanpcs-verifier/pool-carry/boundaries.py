"""Exercise complete small trees by changing only TREE_DEPTH in both pool sources."""
from hashlib import sha256
import json
from replay import HERE, CLAIM, POOL, BRANCH, DEPOSIT, build, call_data, get, local_chain, pay, tx, w

def run(source, d):
    marker = 'uint256 public constant TREE_DEPTH = 20'
    assert source.count(marker) == 1
    pool = build(POOL, source.replace(marker, f'uint256 public constant TREE_DEPTH = {d}'))
    states = []
    with local_chain() as call:
        sender, = call('eth_accounts', [])
        addr = tx(call, sender, '0x'+pool['bytecode']['object']+(w(sender)+w(CLAIM['vk'])+w(1)).hex())['contractAddress']
        def observe():
            slots = ['currentRoot()', 'currentEpoch()', 'nextLeafIndex()']
            return [get(call, addr, call_data(pool, sig)).hex() for sig in slots] + [
                get(call, addr, call_data(pool, BRANCH, i)).hex() for i in range(d)]
        def failure(calldata, amount):
            try:
                call('eth_call', [{'from': sender, 'to': addr, 'value': hex(amount), 'data':'0x'+calldata.hex()}, 'latest'])
            except RuntimeError as ex:
                detail = ex.args[0]
                assert 'revert' in detail['message'].lower(), detail
                return detail.get('data')
            raise AssertionError('expected a revert')
        states.append(observe())
        for n in range(2**d):
            cm = sha256(str(n).encode()).digest() if n % 3 == 0 else bytes(32)
            pay(call, sender, addr, call_data(pool, DEPOSIT, int.from_bytes(cm)), 1)
            states.append(observe())
        too_many = failure(call_data(pool, DEPOSIT, 1), 1)
        out_of_range = failure(call_data(pool, BRANCH, d), 0)
        assert states[-1] == observe()
        assert failure(call_data(pool, 'zeros(uint256)', d), 0) == out_of_range
    return states, too_many, out_of_range

if __name__ == '__main__':
    sources = [(root/f'{POOL}.sol').read_text() for root in [HERE.parent/'contracts', HERE]]
    for d in range(1,6):
        a,b = [run(s, d) for s in sources]
        assert a == b
        assert a[1] not in (None, '', '0x') and a[2] == '0x'
        print('depth', d, 'states including full', len(a[0]), 'same public cells, full error and out-of-range revert')
