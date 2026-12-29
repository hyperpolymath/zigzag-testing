#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# The aspect of the source line a patch changes, from the code map.
# usage: label.sh <patch> <code map tsv: file, first line, last line, aspect>
# The line is the first removed line, in the unchanged file's numbering; for a
# patch that only adds, the unchanged line just before the first added one.
awk -v MAP="$2" '
/^--- a\// { f = substr($2, 3); next }
/^\+\+\+ / { next }
/^@@/ { split($2, h, ","); ln = -h[1] - 1; next }
f != "" && !done && /^-/ { ln++; hit = ln; done = 1; next }
f != "" && !done && /^\+/ { if (add == "") add = ln; next }
f != "" && !done { ln++ }
END {
  if (!done) hit = add;
  while ((getline line < MAP) > 0) { if (line ~ /^#/ || line == "") continue; split(line, c, "\t"); if (c[1] == f && hit >= c[2] && hit <= c[3]) { a = c[4]; k++ } }
  printf "%s\t%d\t%s\n", f, hit, (k == 1 ? a : (k ? "AMBIGUOUS" : "UNMAPPED"))
}' "$1"
