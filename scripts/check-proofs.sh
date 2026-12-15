#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Check the proofs in proof/.  Usage: check-proofs.sh [agda|rocq|lean|idris|all]
# Set PROOF_ROOT to check a copy (the self-test does).  Each leg works on a
# temporary copy, so no build product lands in the repository.
set -euo pipefail

root="${PROOF_ROOT:-$(cd "$(dirname "$0")/.." && pwd)/proof}"
leg="${1:-all}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp -r "$root" "$work/proof"

# Unsafe escapes are refused in every proof file, comments included.
scan() {
  if grep -rnE '\b(postulate|believe_me|assert_total|assert_smaller|sorry|Admitted|Axiom|axiom)\b' \
       "$work/proof" --include='*.agda' --include='*.idr' --include='*.lean' --include='*.v'; then
    echo "FAIL: unsafe escape found" >&2; exit 1
  fi
}

agda_flags=(--safe --without-K --cubical-compatible -W error)
agda_leg() {
  for m in ZigzagScaffold ZigzagFrame ZigzagCrossing ZigzagMeasure ZigzagTrace; do
    (cd "$work/proof/agda" && agda "${agda_flags[@]}" -i . "$m.agda")
  done
  echo "PASS: Agda leg, invocation: agda ${agda_flags[*]}"
}

rocq_leg() {
  local out
  if command -v rocq >/dev/null 2>&1; then
    out="$(cd "$work/proof/rocq" && rocq compile ZigzagFrame.v 2>&1)"
  else
    out="$(cd "$work/proof/rocq" && coqc ZigzagFrame.v 2>&1)"
  fi
  echo "$out"
  local want got
  want="$(grep -c '^Print Assumptions' "$work/proof/rocq/ZigzagFrame.v")"
  got="$(grep -c 'Closed under the global context' <<<"$out" || true)"
  [ "$want" -gt 0 ] && [ "$got" = "$want" ] \
    || { echo "FAIL: $got of $want Rocq theorems closed under the global context" >&2; exit 1; }
  echo "PASS: Rocq leg, $got of $want printed theorems closed under the global context"
}

lean_leg() {
  local out
  out="$(cd "$work/proof/lean" && lake build 2>&1)" || { echo "$out"; echo "FAIL: lake build" >&2; exit 1; }
  echo "$out"
  local want got
  want="$(grep -c '^#print axioms' "$work/proof/lean/ZigzagFrame.lean")"
  got="$(grep -c 'does not depend on any axioms' <<<"$out" || true)"
  [ "$want" -gt 0 ] && [ "$got" = "$want" ] \
    || { echo "FAIL: $got of $want Lean theorems depend on no axiom" >&2; exit 1; }
  echo "PASS: Lean leg under lake, $got of $want printed theorems depend on no axiom"
}

idris_leg() {
  for m in ZigzagScaffold ZigzagFrame; do
    (cd "$work/proof/idris" && idris2 --check "$m.idr")
  done
  echo "PASS: Idris 2 API files type-check"
}

scan
case "$leg" in
  agda)  agda_leg ;;
  rocq)  rocq_leg ;;
  lean)  lean_leg ;;
  idris) idris_leg ;;
  all)   agda_leg; rocq_leg; lean_leg; idris_leg ;;
  *) echo "usage: $0 [agda|rocq|lean|idris|all]" >&2; exit 2 ;;
esac
