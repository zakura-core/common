#!/bin/bash
# continuation of driver.sh with a reduced list (the machine is shared with other jobs)
cd /tmp/claude-0/s/819529963963/scratchpad/t100/mask
while pgrep -x rkb3072 >/dev/null; do sleep 3; done
export OMP_NUM_THREADS=3 OMP_WAIT_POLICY=passive
run(){ bin=$1; shift; ./$bin "$@" -g0z -U -sigma; ./$bin "$@" -msg; }
{
run rkb3072 -seed 205 -A 29696 -p0 16-19,24-27 -x1 2,3 -nx1 4 -nx0 2
run rkb3072 -seed 206 -A 29696 -p1 16-31 -x1 0,1,2,3 -nx1 6 -nx0 2
run rkb3072 -seed 207 -A 29696 -p0 16-18,24-25 -p1 3 -x1 2 -nx1 4 -nx0 2
echo "### contrast at 2048 (stand-in)"
run rkb2048 -seed 206 -p1 16-31 -x1 0,1,2,3 -nx1 6 -nx0 2
run rkb2048 -seed 201 -p0 0-5 -x1 0,1 -nx1 4 -nx0 2
} > bat_forced2.log 2>&1
{ for s in 601 602 603; do run rkb3072split -seed $s -A 29696 -nx0 3 -x1 0,1 -nx1 6; done
  run rkb3072split -seed 607 -A 29696 -p0 0-5 -x1 0,1 -nx1 4 -nx0 2; } > bat3072split.log 2>&1
{ for s in 301 302 303 304; do run rkb2560 -seed $s -A 30100 -nx0 3 -x1 0,1 -nx1 6; done; } > bat2560.log 2>&1
{ for s in 401 402 403 404; do run rkb4096 -seed $s -A 28672 -nx0 3 -x1 0,1 -nx1 6; done; } > bat4096.log 2>&1
{ run rkb3072 -seed 501 -A 29600 -nx0 3 -x1 0,1 -nx1 6
  run rkb3072 -seed 511 -A 29000 -nx0 3 -x1 0,1,2,3 -nx1 6; } > bat3072_other.log 2>&1
echo DONE > driver.done
