#!/bin/bash
# reg4 n=17 decision mode, 8 res/mod parts, ONE process at a time (other core used by local search)
D=$(cd "$(dirname "$0")" && pwd)
while pgrep -f "gen_cayley.py" >/dev/null || pgrep -f sqcheck_wide >/dev/null; do sleep 10; done
for r in 0 1 2 3 4 5 6 7; do
  T0=$(date +%s)
  geng -c -d4 -D4 -q 17 $r/8 | $D/sqcheck -k 20 -o $D/out/reg4_n17_dec_part$r.hits 2> $D/out/reg4_n17_dec_part$r.log
  echo "$(date -u +%FT%TZ) class=reg4 n=17 mode=dec part=$r/8 time=$(( $(date +%s)-T0 ))s :: $(cat $D/out/reg4_n17_dec_part$r.log | tr '\n' ' ')" >> $D/bounds.log
done
