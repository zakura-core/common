#!/bin/bash
D=/tmp/claude-0/s/819529963963/scratchpad/rs/geoms; G=$D/geo; L=$D/logs
run(){ tag=$1; shift; $G "$@" >> $L/$tag.log 2>&1; }
(run d30916_gen n=16 data=30916 seed=107 trials=13 tg=0) &
(run d34525_gen n=16 data=34525 seed=107 trials=13 tg=0) &
(run d51931_gen n=16 data=51931 seed=107 trials=13 tg=0) &
(run d62280_gen n=16 data=62280 seed=107 trials=13 tg=0) &
(run d69332_gen n=17 data=69332 seed=107 trials=7 tg=0) &
(run d69332_gen n=17 data=69332 seed=114 trials=6 tg=0) &
(run d100656_gen n=17 data=100656 seed=107 trials=7 tg=0) &
(run d100656_gen n=17 data=100656 seed=114 trials=6 tg=0) &
(run d114581_gen n=17 data=114581 seed=107 trials=7 tg=0) &
(run d114581_gen n=17 data=114581 seed=114 trials=6 tg=0) &
(for a in 30916 62280; do run d${a}_rule n=16 data=$a seed=400 trials=2 rule=1 tg=0; run d${a}_dead n=16 data=$a seed=303 trials=1 dead=3 tg=0; run d${a}_dead n=16 data=$a seed=306 trials=1 dead=6 tg=0; done; for a in 34525 51931; do run d${a}_rule n=16 data=$a seed=400 trials=1 rule=1 tg=0; run d${a}_dead n=16 data=$a seed=303 trials=1 dead=3 tg=0; done) &
(run d114581_rule n=17 data=114581 seed=400 trials=2 rule=1 tg=0; run d114581_dead n=17 data=114581 seed=303 trials=1 dead=4 tg=0; run d69332_rule n=17 data=69332 seed=400 trials=1 rule=1 tg=0; run d100656_rule n=17 data=100656 seed=400 trials=1 rule=1 tg=0; run d100656_dead n=17 data=100656 seed=303 trials=1 dead=3 tg=0; run d69332_dead n=17 data=69332 seed=303 trials=1 dead=3 tg=0) &
(for p in 1 2 3 5; do run d30916_pos n=16 data=30916 seed=$((200+p)) trials=1 pos=$p tg=0; done; for p in 1 3 5; do run d114581_pos n=17 data=114581 seed=$((200+p)) trials=1 pos=$p tg=0; done) &
wait
echo Q3 >> $L/done.flag
