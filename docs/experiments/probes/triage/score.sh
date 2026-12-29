#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# One line per fault, then the counts the criteria use.
# usage: score.sh <dir of probe outputs> <dir of patches> <inventory tsv> <owners tsv> <code map tsv> <fault ids...>
d=$(dirname "$0"); out=$1; pat=$2; inv=$3; own=$4; map=$5; shift 5
for id in "$@"; do
  l=$(bash "$d/label.sh" "$pat/$id.patch" "$map" | cut -f3)
  t=$(bash "$d/triage.sh" "$out/$id.txt" "$inv" "$own")
  r=$(bash "$d/triage.sh" "$out/$id.txt" "$inv" "$own" rotate | grep -o 'B=[^ ]*' | cut -d= -f2)
  a=$(grep -o ' A=[^ ]*' <<<"$t" | cut -d= -f2); b=$(grep -o ' B=[^ ]*' <<<"$t" | cut -d= -f2)
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$id" "$l" "$a" "$b" "$r" "$t"
done | awk -F'\t' '
function hit(ans, l) { return index("+" ans "+", "+" l "+") > 0 }
{ print; split($6, k, /[ =]/); live = k[4]; crash = k[8];
  if (live == 0) { dead = dead " " $1; next }
  if ($2 == "UNMAPPED" || $2 == "AMBIGUOUS" || crash >= live) { un = un " " $1; next }
  n++; c[$2]++; A += hit($3, $2); As += ($3 == $2); B += hit($4, $2); Bs += ($4 == $2); R += hit($5, $2);
  la[$2] += hit($3, $2) }
END { for (x in c) if (c[x] > best) { best = c[x]; who = x }
  printf "scored=%d A=%d (sole %d) B=%d (sole %d) B-rotated=%d constant=%d (%s)\n", n, A, As, B, Bs, R, best, who;
  s = ""; for (x in c) s = s x " " la[x] + 0 "/" c[x] "  "; print "A by label: " s; print "not live:" dead; print "unscored:" un }'
