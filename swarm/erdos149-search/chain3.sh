#!/bin/bash
# waits for the running reg4 n=16 job; Cayley probe (1 core, short); then reg4 n=17 decision mode in 8 parts, 2 at a time
D=$(cd "$(dirname "$0")" && pwd)
P=/Users/tkong0321/erdos-hunt/.venv/bin/python
while pgrep -f "run_range.sh reg4 16" >/dev/null; do sleep 10; done
T0=$(date +%s)
$P $D/gen_cayley.py 64 | labelg -q | sort -u > $D/out/cayley64.g6
$D/sqcheck_wide -x 17 -t 17 -o $D/out/cayley64.hits < $D/out/cayley64.g6 2> $D/out/cayley64.log
echo "$(date -u +%FT%TZ) class=cayley(order<=64: cyclic, ZpxZq, metacyclic incl. dihedral; Delta<=4, deg 3 or 4) mode=x17 time=$(( $(date +%s)-T0 ))s :: $(cat $D/out/cayley64.log | tr '\n' ' ')" >> $D/bounds.log
part() {
  r=$1; T0=$(date +%s)
  geng -c -d4 -D4 -q 17 $r/8 | $D/sqcheck -k 20 -o $D/out/reg4_n17_dec_part$r.hits 2> $D/out/reg4_n17_dec_part$r.log
  echo "$(date -u +%FT%TZ) class=reg4 n=17 mode=dec part=$r/8 time=$(( $(date +%s)-T0 ))s :: $(cat $D/out/reg4_n17_dec_part$r.log | tr '\n' ' ')" >> $D/bounds.log
}
for r in 0 2 4 6; do
  part $r & part $((r+1)) & wait
done
