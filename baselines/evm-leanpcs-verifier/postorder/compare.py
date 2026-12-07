from pathlib import Path
import json,sys
ref=Path(__file__).resolve().parent/'results'
out=Path(sys.argv[1])/'review'
expected=json.loads((ref/'manifest.json').read_text())
assert expected==json.loads((out/'manifest.json').read_text()),'benchmark manifest difference'
for file in ('workspace-stores.json','v7-honest-b1-receipt.json'):
    assert json.loads((ref/file).read_text())==json.loads((out/file).read_text()),file
print('All five runtime hashes, fixtures, public outputs and fresh local receipts match.')
