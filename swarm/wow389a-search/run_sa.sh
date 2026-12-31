#!/bin/bash
# usage: run_sa.sh nlo nhi seeds iters outfile
lo=$1; hi=$2; seeds=$3; iters=$4; out=$5
for n in $(seq $lo $hi); do
  best=-999; bl=""
  for s in $(seq 1 $seeds); do
    r=$(./sa389 $n $iters $((s*1000+n)) | grep -E "best=|COUNTEREXAMPLE" | tail -2)
    if echo "$r" | grep -q COUNTEREXAMPLE; then echo "n=$n seed=$s $r" >> $out; fi
    b=$(echo "$r" | grep -o "best=-*[0-9]*" | tail -1 | cut -d= -f2)
    if [ -n "$b" ] && [ "$b" -gt "$best" ]; then best=$b; bl=$(echo "$r" | grep "^it=" | tail -1); fi
  done
  echo "n=$n seeds=$seeds iters=$iters best_score=$best ($bl)" >> $out
done
