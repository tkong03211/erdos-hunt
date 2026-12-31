#!/bin/bash
# waits for the running reg4 n=16 job, then d3D4 n=15 (2 splits), then reg4 n=17 in 8 parts, 1 process at a time
D=$(cd "$(dirname "$0")" && pwd)
while pgrep -f "run_range.sh reg4 16" >/dev/null; do sleep 10; done
$D/run_range.sh d3D4 15 x18 2
for r in 0 1 2 3 4 5 6 7; do
  T0=$(date +%s)
  geng -c -d4 -D4 -q 17 $r/8 | $D/sqcheck -k 20 -o $D/out/reg4_n17_dec_part$r.hits 2> $D/out/reg4_n17_dec_part$r.log
  echo "$(date -u +%FT%TZ) class=reg4 n=17 mode=dec part=$r/8 time=$(( $(date +%s)-T0 ))s :: $(cat $D/out/reg4_n17_dec_part$r.log | tr '\n' ' ')" >> $D/bounds.log
done
