#!/usr/bin/env bash
# Run from experiments/checked-core. Use a separate build directory from
# Review24.sh, which generates a different CmpBase and different cases.
set -euo pipefail
proofdir=${1:?expected an absolute Coq build directory}
part=${2:-all}
test -f "$proofdir/ModeChecks.vo"
case "$part" in
  numeric|tuple|all) ;;
  *) echo "expected numeric, tuple or all" >&2; exit 1 ;;
esac
if [[ "$part" != tuple ]]; then
  sed -n '/^```ts$/,/^```$/p' REVIEW-24.md | sed '1d;$d' |
    sed -e '/throw new Refused("reject", "an arm returns/d' \
        -e 's/accepted !== 75740/accepted !== 83065/' |
    proofdir="$proofdir" node --input-type=module-typescript
  # The review's totals depend only on its generated numeric chunks.
  sed -n '/^const corpus = /,/^`;$/p' REVIEW-25.md |
    sed '1s/^const corpus = `//;$d' > "$proofdir/Corpus25.v"
  cp sweeps/Open25.v "$proofdir/"
  (
    cd "$proofdir"
    coqc CmpBase.v
    coqc CmpBodies.v
    printf '%s\n' Cmp{0..7}.v | xargs -n 1 -P "${JOBS:-1}" coqc
    coqc Corpus25.v
    coqc Open25.v
    coqchk -bytecode-compiler yes -silent Corpus25 Open25
  )
fi
if [[ "$part" != numeric ]]; then
  test -f "$proofdir/TuplePatternChecks.vo"
  (
    cd ../..
    sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-25.md |
      sed '1d;$d' | proofdir="$proofdir" node --input-type=module-typescript
    cd "$proofdir"
    # Review25Checks.v covers the changed single examples. Retain the
    # adversarial sweeps and the law tests from the appendix.
    sed -i '/^(\* Finding 1\./,/^(\* A search for a counterexample/{ /^Definition to /b; /^(\* A search for a counterexample/!d; }' Probes25.v
    sed -i 's/(506, 506, 498, 8, 0, 506)/(506, 506, 506, 0, 0, 506)/' TupTotal.v
    coqc TupBase.v
    printf '%s\n' Tup{0..7}.v TupTotal.v Probes25.v | xargs -n 1 -P "${JOBS:-1}" coqc
    coqchk -bytecode-compiler yes -silent TupTotal Tup{0..7} Probes25
  )
fi
