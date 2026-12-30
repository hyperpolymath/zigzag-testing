#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Two launches of each patched build, one after another, alone on the machine.
# usage: run-faults.sh <burble checkout> <dir of *.patch> <out dir>
# The checkout must be clean. MIX_ENV=test is set here; mix must be on PATH.
# Writes <id>.a and <id>.b for a build that runs, <id>.log always.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$1" && pwd); patches=$(cd "$2" && pwd); mkdir -p "$3"; out=$(cd "$3" && pwd)
export MIX_ENV=test
cd "$repo" || exit 2
[ -z "$(git status --porcelain)" ] || { echo "checkout is not clean" >&2; exit 2; }
trap 'git checkout -q -- server/lib' EXIT
for p in "$patches"/*.patch; do
  id=$(basename "$p" .patch); log="$out/$id.log"; : > "$log"; rm -f "$out/$id.a" "$out/$id.b"
  git checkout -q -- server/lib
  if ! git apply "$p" 2>>"$log"; then echo "$id does not apply"; continue; fi
  if ! (cd server && mix compile >>"$log" 2>&1); then echo "$id does not compile"; continue; fi
  for n in a b; do
    (cd server && OUT="$out/$id.$n" timeout 600 mix run --no-compile "$here/harness.exs" >>"$log" 2>&1) || rm -f "$out/$id.$n"
  done
  if [ -f "$out/$id.a" ] && [ -f "$out/$id.b" ]; then echo "$id ran $(grep -c '^DIED' "$log") died"; else echo "$id gave no trace"; fi
done
git checkout -q -- server/lib; (cd server && mix compile >/dev/null 2>&1)
