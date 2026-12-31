#!/bin/bash
# run_range.sh CLASS N MODE NPROC
#   CLASS: reg4  (geng -c -d4 -D4)   |  d3D4 (geng -c -d3 -D4)
#   MODE : exact (full sq histogram) |  dec (decide sq<=20 only)
#   NPROC: number of res/mod splits run in parallel (<=2 on shared machine)
set -u
D=$(cd "$(dirname "$0")" && pwd)
CLASS=$1; N=$2; MODE=$3; NP=${4:-1}
OUT=$D/out; mkdir -p "$OUT"
case $CLASS in
  reg4) GOPT="-c -d4 -D4" ;;
  d3D4) GOPT="-c -d3 -D4" ;;
  *) echo bad class; exit 1 ;;
esac
case $MODE in
  exact) COPT="-t 18" ;;
  dec) COPT="-k 20" ;;
  x17) COPT="-x 17 -t 18" ;;
  x18) COPT="-x 18 -t 18" ;;
esac
T0=$(date +%s)
for ((r=0; r<NP; r++)); do
  ( geng $GOPT -q $N $r/$NP | "$D/sqcheck" $COPT -o "$OUT/${CLASS}_n${N}_${MODE}_$r.hits" ) \
     2> "$OUT/${CLASS}_n${N}_${MODE}_$r.log" &
done
wait
T1=$(date +%s)
SUMMARY=$(cat "$OUT"/${CLASS}_n${N}_${MODE}_*.log | tr '\n' ' ')
echo "$(date -u +%FT%TZ) class=$CLASS n=$N mode=$MODE splits=$NP time=$((T1-T0))s :: $SUMMARY" >> "$D/bounds.log"
echo "done $CLASS $N $MODE $((T1-T0))s"
