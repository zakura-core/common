#!/bin/bash
# BEEP-level timings (mode=x5-time), the three harness builds interleaved; same seeds
. /tmp/claude-0/s/819529963963/scratchpad/rp/impl/scripts/geo.sh
export RAYON_NUM_THREADS=2
: > $R/logs/timing_harness.log
for rep in 1 2 3 4 5; do for cfg in "$KS" "$JS" "$PAY" "$KSV"; do for b in 2048 3072 p; do
  echo "BUILD $b rep $rep load $(cut -d' ' -f1 /proc/loadavg)" >> $R/logs/timing_harness.log
  $R/tgt-h$b/release/hinoki-rank-experiment mode=x5-time $cfg seed=$((9100+rep)) trials=8 dump=0 2>&1 | grep TIME >> $R/logs/timing_harness.log
done; done; done
echo done > $R/logs/timing_harness.done
