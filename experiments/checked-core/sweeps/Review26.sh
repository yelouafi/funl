#!/usr/bin/env bash
# From experiments/checked-core, with the relational modules compiled.
set -euo pipefail
proofdir=${1:?expected an absolute Coq build directory}
test -f "$proofdir/Review26Checks.vo"
(
  cd ../..
  sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-26.md |
    sed '1d;$d' | proofdir="$proofdir" node --input-type=module-typescript
)
# Keep the finite contract comparison. Its upper projection is now optional.
sed -i 's/hi <=? atSize (maximum r) n/upto (Some hi) (upperAt r n)/' "$proofdir/RecTotal.v"
# Review26Checks.v carries the changed single examples. Reuse the original
# adversarial pool and request sets, certifying once per mode.
sed -n '1,4p; /^Definition same :=/p; /^Definition usual :=/p; /^(\* A search/,/^Definition wrong /{ /^Definition wrong /!p; }' \
  "$proofdir/Probes26.v" > "$proofdir/Safety26.v"
cat sweeps/Safety26.v >> "$proofdir/Safety26.v"
cp sweeps/Coverage26.v "$proofdir/"
(
  cd "$proofdir"
  coqc RecBase.v
  printf '%s\n' Safety26.v RecTotal.v Rec{0..5}.v | xargs -n 1 -P "${JOBS:-2}" coqc
  coqc Coverage26.v
  coqchk -bytecode-compiler yes -silent Coverage26 RecTotal Rec0 Rec1 Rec2 Rec3 Rec4 Rec5 Safety26
)
