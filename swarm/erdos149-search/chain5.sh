#!/bin/bash
# second lane for reg4 n=17 (parts 7,6,5,4 descending) after local search batch finishes
D=$(cd "$(dirname "$0")" && pwd)
while pgrep -f "ls_batch.sh" >/dev/null; do sleep 10; done
for r in 7 6 5 4; do
  [ -e $D/out/reg4_n17_dec_part$r.log ] && continue
  T0=$(date +%s)
  geng -c -d4 -D4 -q 17 $r/8 | $D/sqcheck -k 20 -o $D/out/reg4_n17_dec_part$r.hits 2> $D/out/reg4_n17_dec_part$r.log
  echo "$(date -u +%FT%TZ) class=reg4 n=17 mode=dec part=$r/8 time=$(( $(date +%s)-T0 ))s :: $(cat $D/out/reg4_n17_dec_part$r.log | tr '\n' ' ')" >> $D/bounds.log
done
