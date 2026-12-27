#!/bin/bash
R=/tmp/claude-0/s/819529963963/scratchpad/r3k/run
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
X=lo15of16,rnd15of16,lo3of4,rnd3of4,lo31of32,rnd31of32,lo63of64,rnd63of64,rnd1of2,rnd7of8+l1,lo15of16+l1,lo63of64+l1
export RAYON_NUM_THREADS=2
for p in 3072 2048; do
 echo "\$ tgt-h$p mode=x5-run $KS seed=7351 trials=1 dump=0 force=$X force_trials=1" > $R/logs/ks13_p${p}_extra.rust.log
 $R/tgt-h$p/release/hinoki-rank-experiment mode=x5-run $KS seed=7351 trials=1 dump=0 force=$X force_trials=1 >> $R/logs/ks13_p${p}_extra.rust.log 2>&1
done
echo done > $R/logs/queue3.done
