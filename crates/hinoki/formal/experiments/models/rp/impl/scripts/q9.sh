#!/bin/bash
# real-circuit timings: one orchard test per data size, one process per test, the three builds interleaved
R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
while [ ! -f $R/logs/q8.done ]; do sleep 5; done
bin(){ if [ $1 = p ]; then echo $R/tgt-ti-p/release/deps/orchard-7e1e4131d2987541; else grep -o '(/[^)]*deps/orchard-[0-9a-f]*)' $R/logs/orchard_build_$1.log | tr -d '()' | head -1; fi; }
for v in 2048 3072 p; do : > $R/logs/timing_real_$v.log; done
for round in 1 2 3 4; do for t in $(cat $R/scripts/tests.txt); do for v in 2048 3072 p; do
  cd $R/ti-$v/crates/orchard
  echo "ROUND $round TEST $t load $(cut -d' ' -f1 /proc/loadavg)" >> $R/logs/timing_real_$v.log
  RP_TIME=1 timeout 300 $(bin $v) --exact $t --test-threads=1 --nocapture 2>&1 | grep 'RPTIME\|test result' >> $R/logs/timing_real_$v.log
done; done; done
echo done > $R/logs/q9.done
