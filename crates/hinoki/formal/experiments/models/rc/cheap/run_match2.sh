#!/bin/bash
for d in 30916 34525 51931 62280; do ./match mode=m16 logn=16 data=$d trials=10 per=1000 seed=21; done
for d in 69332 100656 114581; do ./match mode=m16 logn=17 data=$d trials=10 per=1000 seed=22; done
for d in 30916 62280; do ./match mode=m16 logn=16 data=$d trials=1 per=3 seed=24 force=1; done
./match mode=m16 logn=17 data=114581 trials=1 per=3 seed=25 force=1
./match mode=m13 law=stock trials=3 seed=26 force=1
./match mode=m13 law=rulep trials=100000 seed=12
./match mode=m16 logn=16 data=30916 kmix=all trials=1 per=50000 seed=23
