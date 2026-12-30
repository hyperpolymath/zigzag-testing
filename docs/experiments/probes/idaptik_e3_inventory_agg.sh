#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Aggregates one fault's probe output into the predictor's verdict.
# usage: e9_agg.sh <probe output> <inventory tsv>  -> one line: class, prediction, flagged?, d0 rows, counts
out=$1; inv=$2
awk -F'\t' -v OUT="$out" '
BEGIN { n=0 }
FNR==NR { if ($0 !~ /^#/ && $0 != "") { name[n]=$1 "." $2; str[n]=$3; n++ } next }
' "$inv" /dev/null >/dev/null
awk -v INV="$inv" '
BEGIN { FS="\t"; n=0; while ((getline line < INV) > 0) { if (line ~ /^#/ || line == "") continue; split(line, c, "\t"); name[n]=c[2]; kind[n]=c[1]; str[n]=c[3]; n++ } FS=" " }
/^E9O/ { runs++; if ($3 ~ /^INVARIANT/) { flagged++; fl[$3]++ } else if ($3 != "ok") { crashed++ } }
/^E9D/ { live++; for (i=3;i<=NF;i++) { split($i, kv, "="); if (kv[1]=="snap" && kv[2]=="1") snap=1; if (kv[1]=="len" && kv[2]=="1") len++; if (kv[1]=="d0" && kv[2]!="") { m=split(kv[2], a, ","); for(j=1;j<=m;j++) d0[a[j]]=1 } if (kv[1]=="d" && kv[2]!="") { m=split(kv[2], a, ","); for(j=1;j<=m;j++) d[a[j]]=1 } } }
END {
  ex0=0; for (i in d0) if (str[i]=="exact") ex0=1;
  owned=0; for (i in d) if (str[i]!="none" && str[i]!="read") owned=1;
  if (live==0) pred="not-live"; else if (snap) pred="flagged(snap)"; else if (ex0) pred="flagged(exact)"; else if (!owned) pred="missed"; else pred="none";
  s0=""; for (i=0;i<n;i++) if (i in d0) s0=s0 name[i] ":" str[i] " ";
  sd=""; for (i=0;i<n;i++) if ((i in d) && str[i]!="none" && str[i]!="read") sd=sd name[i] ":" str[i] " ";
  f=""; for (k in fl) f=f k "=" fl[k] " ";
  printf "live_runs=%d flagged_runs=%d crashed_runs=%d len=%d | pred=%s | actual=%s | d0: %s| owned in d: %s| %s\n", live, flagged+0, crashed+0, len+0, pred, (live==0?"not-live":(flagged>0?"FLAGGED":"missed")), s0, sd, f
}' "$out"
