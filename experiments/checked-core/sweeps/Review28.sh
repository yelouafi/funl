#!/usr/bin/env bash
# Replay the review's searches, caching each declaration's verdict.
# The examples and strengthened results are in Review28Checks.v.
set -euo pipefail
proofdir=${1:?expected an absolute Coq build directory}
test -f "$proofdir/TupleCompositionChecks.vo"
block() {
  awk -v wanted="$1" '/^```coq$/ { seen++; on = (seen == wanted); next }
    /^```$/ { on = 0 } on' REVIEW-28.md
}
{
  block 2 | sed '/^Example no_hint/,$d'
  cat sweeps/Outcomes28.v
  block 2 | sed -n '/^Example no_hint/,$p' |
    sed 's/^Proof\. vm_compute\./Proof. rewrite cached_reports. vm_compute./'
} > "$proofdir/Replay28.v"
block 3 > "$proofdir/Queries28.v"
(
  cd "$proofdir"
  coqc Replay28.v
  coqc Queries28.v
  coqchk -bytecode-compiler yes -silent Replay28 Queries28
)
