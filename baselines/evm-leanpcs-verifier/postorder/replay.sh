#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
work=${1:-"$dir/.work"}
python3 "$dir/prepare.py" "$work"
cd "$work"
export RAYON_NUM_THREADS=1 TOKIO_WORKER_THREADS=1 OMP_NUM_THREADS=1 OMP_THREAD_LIMIT=1
forge=${FORGE:-forge}
solc=${SOLC:-solc}
measure() {
  (cd "$1" && "$forge" test --use "$solc" --match-test "$2" -vv) > "$3"
}
measure observed testVectors observe.log
python3 make-main.py
node reorder.mjs > reorder.log
node confirm-encoding.mjs > confirm-encoding.log
node workspace.mjs > review/workspace-stores.log
measure baseline testVectors baseline.log
measure variant 'testVectors|testProfileAndState' review/v7-guarded.log
measure mainline testVectors mainline.log
measure mainlinedfs testVectors review/mainline-guarded.log
measure v6 testVectors v6.log
python3 gen-unit.py
measure unit 'testSmallCompleteTrees|testGuards' review/evm-boundary.log
node prove-order-test.mjs > review/prover.log
python3 exhaustive.py > exhaustive.log
python3 measured.py > review/measured.log
node invert-b1.mjs
python3 fresh-b1.py > review/fresh-b1.log
python3 "$dir/compare.py" "$work"
