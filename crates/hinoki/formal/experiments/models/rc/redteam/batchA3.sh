#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/rc/redteam
r(){ bin=$1; tag=$2; shift 2; ./$bin "$@" > logs/A_$tag.log 2>logs/A_$tag.err; }
case $1 in
1) r rf2048 2048_16_30916  n=16 data=30916  count=100 seed=7110001; r rf2048 2048_16_34525 n=16 data=34525 count=60 seed=7150001; r rf3072 3072_16_30916 n=16 data=30916 count=100 seed=7230001;;
2) r rf2048 2048_16_62280  n=16 data=62280  count=100 seed=7120001; r rf2048 2048_16_51931 n=16 data=51931 count=60 seed=7160001; r rf3072 3072_16_62280 n=16 data=62280 count=100 seed=7210001;;
3) r rf2048 2048_17_114581 n=17 data=114581 count=30 seed=7130001; r rf2048 2048_17_69332 n=17 data=69332 count=30 seed=7140001;;
4) r rf2048 2048_17_100656 n=17 data=100656 count=30 seed=7170001; r rf3072 3072_17_114581 n=17 data=114581 count=30 seed=7220001;;
esac
echo done > logs/A3_$1.done
