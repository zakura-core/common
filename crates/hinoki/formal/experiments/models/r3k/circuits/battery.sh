#!/bin/bash
# battery.sh: chain checker on real key-switch authorization transcripts (3,072 pads) and adversarial variants
cd /tmp/claude-0/s/819529963963/scratchpad/r3k/circuits
D=dump/ks3072; P=x4_p13_d3692_pads3072_s7301
run(){ tag=$1; shift; ./ksa "$@" > logs/ksa_$tag.log 2>&1; echo "$tag: $(grep RESULT logs/ksa_$tag.log)"; }
run t1 $D/${P}_t1.bin
run t2 $D/${P}_t2.bin
run t1_cluster $D/${P}_t1.bin -cluster
run t2_coll1 $D/${P}_t2.bin -coll 1 -x 4000 -nx 3
run t2_coll2 $D/${P}_t2.bin -coll 2 -x 4000 -nx 3
run t3_coll3 $D/${P}_t3.bin -coll 3 -x 4000 -nx 3
run t3_coll5 $D/${P}_t3.bin -coll 5 -x 4000 -nx 3
run t4_dead3 $D/${P}_t4.bin -dead 3 -nx 3
run t4_dead12 $D/${P}_t4.bin -dead 12 -nx 3
run t5_dead6_cluster $D/${P}_t5.bin -dead 6 -cluster
run t3 $D/${P}_t3.bin
run t4 $D/${P}_t4.bin
run t5 $D/${P}_t5.bin
