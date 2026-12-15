#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Negative controls for scripts/check-proofs.sh: each deliberately broken
# copy of proof/ must make the named leg FAIL.  A gate that cannot fail
# proves nothing.  Usage: check-proofs-selftest.sh [agda|rocq|lean|idris|all]
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
leg="${1:-all}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fails=0

# control NAME LEG FILE SED-EXPRESSION
control() {
  local name="$1" l="$2" file="$3" expr="$4"
  rm -rf "$tmp/proof"; cp -r "$here/../proof" "$tmp/proof"
  sed -i "$expr" "$tmp/proof/$file"
  if cmp -s "$tmp/proof/$file" "$here/../proof/$file"; then
    echo "BROKEN CONTROL: $name changed nothing"; fails=$((fails+1)); return
  fi
  if PROOF_ROOT="$tmp/proof" bash "$here/check-proofs.sh" "$l" >/dev/null 2>&1; then
    echo "NOT CAUGHT: $name"; fails=$((fails+1))
  else
    echo "caught: $name"
  fi
}

run() { [ "$leg" = all ] || [ "$leg" = "$1" ]; }

if run agda; then
  # The frame proof without hypothesis H2 applied: ill-typed.
  control "agda: frame drops the step-frame hypothesis" agda agda/ZigzagFrame.agda \
    's/step-frame st l (λ w → dis l w fl)/refl/'
  # An escape hatch: refused by the scan and by --safe.
  control "agda: escape hatch added" agda agda/ZigzagFrame.agda \
    '$a postulate oops : ⊥'
fi
if run rocq; then
  control "rocq: frame proof cut short" rocq rocq/ZigzagFrame.v \
    's/intro w. exact (dis l w fl)./exact I./'
  control "rocq: H2 turned into an axiom" rocq rocq/ZigzagFrame.v \
    's/^  Hypothesis step_frame/  Axiom step_frame/'
fi
if run lean; then
  control "lean: frame uses the wrong witness" lean lean/ZigzagFrame.lean \
    's/(fun w => dis l w fl)) h/(fun w => dis l w w)) h/'
  control "lean: escape hatch in ZZ-5" lean lean/ZigzagFrame.lean \
    's/  | done => exact Checked.done h/  | done => sorry/'
fi
if run idris; then
  control "idris: soundEnd returns the wrong evidence" idris idris/ZigzagScaffold.idr \
    's/  soundEnd (CheckedCons _ c) = soundEnd c/  soundEnd (CheckedCons h _) = h/'
fi

[ "$fails" -eq 0 ] || { echo "FAIL: $fails control(s) not caught"; exit 1; }
echo "PASS: every control was caught"
