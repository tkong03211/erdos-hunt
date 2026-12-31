#!/bin/bash
# replaces chain4's lane: waits for part 2 (started by chain4) to finish, logs it, then parts 3,4,5 (skipping started ones)
D=$(cd "$(dirname "$0")" && pwd)
while pgrep -f "geng -c -d4 -D4 -q 17 2/8" >/dev/null; do sleep 10; done
echo "$(date -u +%FT%TZ) class=reg4 n=17 mode=dec part=2/8 time=(see chain4 start ~06:05Z) :: $(cat $D/out/reg4_n17_dec_part2.log | tr '\n' ' ')" >> $D/bounds.log
for r in 3 4 5; do
  [ -e $D/out/reg4_n17_dec_part$r.log ] && continue
  T0=$(date +%s)
  geng -c -d4 -D4 -q 17 $r/8 | $D/sqcheck -k 20 -o $D/out/reg4_n17_dec_part$r.hits 2> $D/out/reg4_n17_dec_part$r.log
  echo "$(date -u +%FT%TZ) class=reg4 n=17 mode=dec part=$r/8 time=$(( $(date +%s)-T0 ))s :: $(cat $D/out/reg4_n17_dec_part$r.log | tr '\n' ' ')" >> $D/bounds.log
done
