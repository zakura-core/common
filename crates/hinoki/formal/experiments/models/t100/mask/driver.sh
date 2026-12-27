#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/t100/mask
while pgrep -x rkb3072 >/dev/null; do sleep 5; done
export OMP_NUM_THREADS=3 OMP_WAIT_POLICY=passive
run(){ bin=$1; shift; ./$bin "$@" -g0z -U -sigma; ./$bin "$@" -msg; }
# (1) 3072: transcripts 109..156; run 1 as before with 3 + 6 probes; run 2 with random gamma_0, pad rank only (no -msg)
{ for s in $(seq 109 156); do
  ./rkb3072 -seed $s -A 29696 -g0z -U -sigma -nx0 3 -x1 0,1 -nx1 6
  ./rkb3072 -seed $s -A 29696 -nx0 3 -x1 0,1 -nx1 6
done; } > bat3072_b.log 2>&1
# (2) forced position sets
{
echo "### forced position sets, 3072 layout"
run rkb3072 -seed 201 -A 29696 -p0 0-5 -x1 0,1 -nx1 4 -nx0 2
run rkb3072 -seed 202 -A 29696 -p0 8-13 -x1 1,0 -nx1 4 -nx0 2
run rkb3072 -seed 203 -A 29696 -p0 0-4 -x1 0,1 -nx1 4 -nx0 2
run rkb3072 -seed 204 -A 29696 -p0 0-6 -x1 0,1 -nx1 4 -nx0 2
run rkb3072 -seed 205 -A 29696 -p0 16-19,24-27 -x1 2,3 -nx1 4 -nx0 2
run rkb3072 -seed 206 -A 29696 -p1 16-31 -x1 0,1,2,3 -nx1 6 -nx0 2
run rkb3072 -seed 207 -A 29696 -p0 16-18,24-25 -p1 3 -x1 2 -nx1 4 -nx0 2
run rkb3072 -seed 208 -A 29696 -p0 0-7 -x0 8,9 -x1 0,1 -nx1 4 -nx0 3
echo "### contrast at 2048 (stand-in)"
run rkb2048 -seed 206 -p1 16-31 -x1 0,1,2,3 -nx1 6 -nx0 2
run rkb2048 -seed 201 -p0 0-5 -x1 0,1 -nx1 4 -nx0 2
} > bat_forced.log 2>&1
{ for s in $(seq 301 305); do run rkb2560 -seed $s -A 30100 -nx0 3 -x1 0,1 -nx1 6; done; } > bat2560.log 2>&1
{ for s in $(seq 401 405); do run rkb4096 -seed $s -A 28672 -nx0 3 -x1 0,1 -nx1 6; done; } > bat4096.log 2>&1
{ for s in 501 502; do run rkb3072 -seed $s -A 29600 -nx0 3 -x1 0,1 -nx1 6; done
  for s in 511 512; do run rkb3072 -seed $s -A 29000 -nx0 3 -x1 0,1,2,3 -nx1 6; done; } > bat3072_other.log 2>&1
{ for s in $(seq 601 604); do run rkb3072split -seed $s -A 29696 -nx0 3 -x1 0,1 -nx1 6; done
  run rkb3072split -seed 607 -A 29696 -p0 0-5 -x1 0,1 -nx1 4 -nx0 2; } > bat3072split.log 2>&1
echo DONE > driver.done
