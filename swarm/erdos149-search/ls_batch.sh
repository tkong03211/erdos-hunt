#!/bin/bash
# ls_batch.sh ITERS SEEDS N1 N2 ... : simulated annealing per n (one core), then exact SAT check of
# the top distinct candidates; one line per (n,seed) appended to bounds.log
D=$(cd "$(dirname "$0")" && pwd)
P=/Users/tkong0321/erdos-hunt/.venv/bin/python
ITERS=$1; SEEDS=$2; shift 2
mkdir -p $D/out/ls
for n in "$@"; do
  for ((s=1; s<=SEEDS; s++)); do
    T0=$(date +%s)
    $D/lsearch $n $ITERS $s 16 > $D/out/ls/n${n}_s$s.txt 2> $D/out/ls/n${n}_s$s.err
    sort -rn $D/out/ls/n${n}_s$s.txt | awk '!seen[$2]++' | head -5 | timeout 900 $P $D/sat_verify.py > $D/out/ls/n${n}_s$s.exact 2>/dev/null
    BEST=$(sort -rn $D/out/ls/n${n}_s$s.exact | head -1 | cut -d' ' -f1-2)
    echo "$(date -u +%FT%TZ) class=localsearch-4reg-connected n=$n seed=$s iters=$ITERS time=$(( $(date +%s)-T0 ))s :: $(tail -1 $D/out/ls/n${n}_s$s.err) ; best exact sq among top-5 IG candidates: ${BEST:-none(<16)}" >> $D/bounds.log
  done
done
