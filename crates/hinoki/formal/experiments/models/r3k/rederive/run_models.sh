#!/bin/bash
# model runs on the real 3,072-pad transcripts of the pinned Recovery geometry
W=/tmp/claude-0/s/819529963963/scratchpad/r3k/rederive
export OMP_NUM_THREADS=1
cd $W/c
./model $W/dump/x4_p16_d30916_pads3072_s7102_t0.bin -probes 3 -first 16 -kmixlast > $W/logs/model_7102_t0_kmixlast.log 2>&1 &
./model $W/dump/x4_p16_d30916_pads3072_s7102_t1.bin -probes 3 -first 40 > $W/logs/model_7102_t1.log 2>&1 &
./model $W/dump_replay/x4_p16_d30916_pads3072_s7103_t0.bin -probes 2 -first 30 > $W/logs/model_7103.log 2>&1 &
wait
for c in 1 2 3 4 5; do ./model $W/dump/x4_p16_d30916_pads3072_s7101_t0.bin -probes 2 -first 33 -coll $c > $W/logs/model_7101_coll$c.log 2>&1 & if [ $c = 3 ]; then wait; fi; done
wait
echo ALLDONE > $W/logs/models.done
