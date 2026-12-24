#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Names an owner for one changed build from where its runs first differ.
# usage: triage_agg.sh <probe output> <inventory tsv> <owners tsv> [rotate]
# The probe's E9D lines give, for each run that differs, the inventory
# columns (by position) that differ at the first differing step, and whether
# that step was a snapshot-and-restore. A run at a snapshot step names
# Persistence; any other names the owners of its first-differing columns.
# The fault's named owner is the aspect named by the most runs; ties are all
# named, and a tie of more than two is no answer. With "rotate", each aspect
# in the owner map is replaced by the next in the list (the control).
out=$1; inv=$2; own=$3; rot=${4:-}
awk -v INV="$inv" -v OWN="$own" -v ROT="$rot" '
BEGIN {
  split("Security Network Sim Ai Persistence Ui", order, " ");
  for (i = 1; i <= 6; i++) nxt[order[i]] = order[i % 6 + 1];
  while ((getline line < OWN) > 0) { if (line ~ /^#/ || line == "") continue; split(line, c, "\t"); owner[c[1] "." c[2]] = c[3] }
  n = 0;
  while ((getline line < INV) > 0) { if (line ~ /^#/ || line == "") continue; split(line, c, "\t"); col[n++] = c[1] "." c[2] }
}
/^E9D/ {
  runs++; delete named; snap = 0; d0 = "";
  for (i = 3; i <= NF; i++) { split($i, kv, "="); if (kv[1] == "snap" && kv[2] == "1") snap = 1; if (kv[1] == "d0") d0 = kv[2] }
  if (snap) named["Persistence"] = 1;
  else if (d0 != "") { m = split(d0, a, ","); for (j = 1; j <= m; j++) { o = owner[col[a[j]]]; if (o == "") o = "?"; named[o] = 1 } }
  else { lenonly++; next }
  for (o in named) { p = (ROT == "rotate" && o in nxt && !snap) ? nxt[o] : o; count[p]++ }
}
END {
  best = 0; for (o in count) if (count[o] > best) best = count[o];
  k = 0; top = "";
  for (i = 1; i <= 6; i++) if (best > 0 && count[order[i]] == best) { top = top (k++ ? "+" : "") order[i] }
  if (k == 0 || k > 2) top = "none";
  all = ""; for (i = 1; i <= 6; i++) if (count[order[i]] > 0) all = all order[i] "=" count[order[i]] " ";
  if (count["?"] > 0) all = all "?=" count["?"];
  printf "runs=%d lenonly=%d named=%s | %s\n", runs + 0, lenonly + 0, top, all
}' "$out"
