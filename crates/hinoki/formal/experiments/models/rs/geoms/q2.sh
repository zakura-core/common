#!/bin/bash
D=/tmp/claude-0/s/819529963963/scratchpad/rs/geoms; G=$D/geo; L=$D/logs
run(){ tag=$1; shift; $G "$@" >> $L/$tag.log 2>&1; }
# round 1: 7 per circuit (24 for ks13)
r1a(){ run ks13_gen n=13 data=3692 seed=100 trials=24; run d30916_gen n=16 data=30916 seed=100 trials=7 tg=0; run d34525_gen n=16 data=34525 seed=100 trials=7 tg=0; }
r1b(){ run d51931_gen n=16 data=51931 seed=100 trials=7 tg=0; run d62280_gen n=16 data=62280 seed=100 trials=7 tg=0; run ks13_rule n=13 data=3692 seed=400 trials=6 rule=1; for d in 1 2 3 5; do run ks13_dead n=13 data=3692 seed=$((300+d)) trials=1 dead=$d uexact=1; done; }
r1c(){ run d69332_gen n=17 data=69332 seed=100 trials=7 tg=0; }
r1d(){ run d100656_gen n=17 data=100656 seed=100 trials=7 tg=0; }
r1e(){ run d114581_gen n=17 data=114581 seed=100 trials=7 tg=0; }
r1f(){ for p in 1 2 3 4 5; do run ks13_pos n=13 data=3692 seed=$((200+p)) trials=1 pos=$p uexact=1; done; run ks13_uex n=13 data=3692 seed=500 trials=3 uexact=1; }
r1a & r1b & r1c & r1d & r1e & r1f & wait
echo R1 >> $L/done.flag
# round 2: extras for the large geometries (mixer rule, forced dead words, special position families)
x1(){ for a in 30916 62280; do run d${a}_rule n=16 data=$a seed=400 trials=2 rule=1 tg=0; run d${a}_dead n=16 data=$a seed=303 trials=1 dead=3 tg=0; run d${a}_dead n=16 data=$a seed=306 trials=1 dead=6 tg=0; done; }
x2(){ run d114581_rule n=17 data=114581 seed=400 trials=2 rule=1 tg=0; run d114581_dead n=17 data=114581 seed=303 trials=1 dead=4 tg=0; run d69332_rule n=17 data=69332 seed=400 trials=1 rule=1 tg=0; }
x3(){ for p in 1 2 3 5; do run d30916_pos n=16 data=30916 seed=$((200+p)) trials=1 pos=$p tg=0; done; for a in 34525 51931; do run d${a}_rule n=16 data=$a seed=400 trials=1 rule=1 tg=0; run d${a}_dead n=16 data=$a seed=303 trials=1 dead=3 tg=0; done; }
x4(){ for p in 1 3 5; do run d114581_pos n=17 data=114581 seed=$((200+p)) trials=1 pos=$p tg=0; done; run d100656_rule n=17 data=100656 seed=400 trials=1 rule=1 tg=0; run d100656_dead n=17 data=100656 seed=303 trials=1 dead=3 tg=0; }
# round 3: fill to 20 per circuit
f1(){ run d30916_gen n=16 data=30916 seed=107 trials=13 tg=0; run d34525_gen n=16 data=34525 seed=107 trials=13 tg=0; }
f2(){ run d51931_gen n=16 data=51931 seed=107 trials=13 tg=0; run d62280_gen n=16 data=62280 seed=107 trials=13 tg=0; }
f3(){ run d69332_gen n=17 data=69332 seed=107 trials=13 tg=0; }
f4(){ run d100656_gen n=17 data=100656 seed=107 trials=13 tg=0; }
f5(){ run d114581_gen n=17 data=114581 seed=107 trials=13 tg=0; }
x1 & x2 & x3 & x4 & f3 & f4 & f5 & wait
echo R2 >> $L/done.flag
f1 & f2 & wait
echo R3 >> $L/done.flag
