#!/bin/bash
D=/tmp/claude-0/s/819529963963/scratchpad/rs/geoms; G=$D/geo; L=$D/logs
w1(){ $G n=13 data=3692 seed=100 trials=24 uexact=1 > $L/ks13_gen.log 2>&1
      for p in 1 2 3 4 5; do $G n=13 data=3692 seed=$((200+p)) trials=2 pos=$p uexact=1; done > $L/ks13_pos.log 2>&1
      for d in 1 2 3 5 8; do $G n=13 data=3692 seed=$((300+d)) trials=2 dead=$d uexact=1; done > $L/ks13_dead.log 2>&1
      $G n=13 data=3692 seed=400 trials=8 rule=1 > $L/ks13_rule.log 2>&1
      $G n=16 data=30916 seed=100 trials=20 > $L/js2_gen.log 2>&1
      $G n=16 data=30916 seed=400 trials=4 rule=1 > $L/js2_rule.log 2>&1
      for d in 1 3 6; do $G n=16 data=30916 seed=$((300+d)) trials=1 dead=$d; done > $L/js2_dead.log 2>&1
      for p in 1 2 3 4 5; do $G n=16 data=30916 seed=$((200+p)) trials=1 pos=$p; done > $L/js2_pos.log 2>&1; }
w2(){ for a in 34525 51931 62280; do $G n=16 data=$a seed=100 trials=20 > $L/d${a}_gen.log 2>&1; done
      for a in 34525 51931 62280; do $G n=16 data=$a seed=400 trials=4 rule=1 > $L/d${a}_rule.log 2>&1; for d in 1 3 6; do $G n=16 data=$a seed=$((300+d)) trials=1 dead=$d; done > $L/d${a}_dead.log 2>&1; done
      for p in 1 2 3 4 5; do $G n=16 data=62280 seed=$((200+p)) trials=1 pos=$p; done > $L/d62280_pos.log 2>&1; }
w3(){ $G n=17 data=69332 seed=100 trials=20 > $L/d69332_gen.log 2>&1
      $G n=17 data=100656 seed=100 trials=10 > $L/d100656_genA.log 2>&1
      $G n=17 data=69332 seed=400 trials=3 rule=1 > $L/d69332_rule.log 2>&1
      for d in 1 3 6; do $G n=17 data=69332 seed=$((300+d)) trials=1 dead=$d; done > $L/d69332_dead.log 2>&1
      $G n=17 data=100656 seed=400 trials=3 rule=1 > $L/d100656_rule.log 2>&1; }
w4(){ $G n=17 data=114581 seed=100 trials=20 > $L/d114581_gen.log 2>&1
      $G n=17 data=100656 seed=110 trials=10 > $L/d100656_genB.log 2>&1
      $G n=17 data=114581 seed=400 trials=3 rule=1 > $L/d114581_rule.log 2>&1
      for d in 1 3 6; do $G n=17 data=114581 seed=$((300+d)) trials=1 dead=$d; done > $L/d114581_dead.log 2>&1
      for p in 1 2 3 4 5; do $G n=17 data=114581 seed=$((200+p)) trials=1 pos=$p; done > $L/d114581_pos.log 2>&1
      for d in 1 3 6; do $G n=17 data=100656 seed=$((300+d)) trials=1 dead=$d; done > $L/d100656_dead.log 2>&1; }
w1 & w2 & w3 & w4 & wait
echo ALLDONE > $L/done.flag
