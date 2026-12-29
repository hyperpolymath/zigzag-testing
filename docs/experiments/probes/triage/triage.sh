#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Names an owner for one changed build. Two answers are printed:
#   A  a run stopped by an owned invariant names that invariant's owner(s);
#      any other run that differs is named as in B
#   B  columns only: a run whose first difference is at a snapshot-and-restore
#      names Persistence; any other names the owners of the columns that differ
#      first; a run that differs only in length names nobody
# The build's answer is the aspect named by the most runs. Ties are all named;
# a tie of more than two is no answer.
# usage: triage.sh <probe output> <inventory tsv> <owners tsv> [rotate]
awk -v INV="$2" -v OWN="$3" -v ROT="${4:-}" '
function vote(cnt, o) { cnt[(ROT == "rotate" && (o in nxt)) ? nxt[o] : o]++ }
function answer(cnt,   i, best, k, top) {
  best = 0; for (i = 1; i <= 6; i++) if (cnt[order[i]] > best) best = cnt[order[i]];
  k = 0; top = "";
  for (i = 1; i <= 6; i++) if (best > 0 && cnt[order[i]] == best) top = top (k++ ? "+" : "") order[i];
  return (k == 0 || k > 2) ? "none" : top
}
function show(cnt,   i, s) { s = ""; for (i = 1; i <= 6; i++) if (cnt[order[i]] > 0) s = s order[i] "=" cnt[order[i]] " "; return s }
BEGIN {
  split("Security Network Sim Ai Persistence Ui", order, " ");
  for (i = 1; i <= 6; i++) nxt[order[i]] = order[i % 6 + 1];
  while ((getline line < OWN) > 0) { if (line ~ /^#/ || line == "") continue; split(line, c, "\t"); owner[c[1] "." c[2]] = c[3] }
  n = 0; while ((getline line < INV) > 0) { if (line ~ /^#/ || line == "") continue; split(line, c, "\t"); col[n++] = c[1] "." c[2] }
  A["_"] = 0; B["_"] = 0
}
/^E9O/ {
  runs++;
  if ($3 ~ /^CRASH/) crash++;
  if ($3 ~ /^INVARIANT/) {
    flagged++; live[$2] = 1; s = $3; sub(/^INVARIANT\[/, "", s); sub(/\].*/, "", s);
    m = split(s, a, ","); for (j = 1; j <= m; j++) vote(A, a[j])
  }
}
/^E9D/ {
  live[$2] = 1; delete named; snap = 0; d0 = ""; inv = ($0 ~ / INVARIANT\[[^ ]*$/);
  for (i = 3; i <= NF; i++) { split($i, kv, "="); if (kv[1] == "snap" && kv[2] == "1") snap = 1; if (kv[1] == "d0") d0 = kv[2] }
  if (snap) named["Persistence"] = 1;
  else if (d0 != "") { m = split(d0, a, ","); for (j = 1; j <= m; j++) named[owner[col[a[j]]]] = 1 }
  else lenonly++;
  for (o in named) { vote(B, o); if (!inv) vote(A, o) }
}
END {
  l = 0; for (r in live) l++;
  printf "runs=%d live=%d flagged=%d crash=%d lenonly=%d A=%s B=%s | A: %s| B: %s\n", runs, l, flagged + 0, crash + 0, lenonly + 0, answer(A), answer(B), show(A), show(B)
}' "$1"
