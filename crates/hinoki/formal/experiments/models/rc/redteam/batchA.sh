#!/bin/bash
# honest-distribution runs of the exact row model (ideal mixer law, uniform distinct positions, uniform challenges), q = 0
cd /tmp/claude-0/s/819529963963/scratchpad/rc/redteam
r(){ bin=$1; tag=$2; shift 2; ./$bin "$@" > logs/A_$tag.log 2>logs/A_$tag.err; }
r rf2048 2048_13_3692   n=13 data=3692   count=600  seed=7100001
r rf3072 3072_13_3692   n=13 data=3692   count=3000 seed=7200001
r rfP    P80_13_3692    n=13 data=3692   count=3000 seed=7300001 res=1280
r rf2048 2048_16_30916  n=16 data=30916  count=600  seed=7110001
r rf2048 2048_16_62280  n=16 data=62280  count=600  seed=7120001
r rf2048 2048_17_114581 n=17 data=114581 count=200  seed=7130001
r rf2048 2048_17_69332  n=17 data=69332  count=200  seed=7140001
r rf2048 2048_16_34525  n=16 data=34525  count=300  seed=7150001
r rf2048 2048_16_51931  n=16 data=51931  count=300  seed=7160001
r rf2048 2048_17_100656 n=17 data=100656 count=200  seed=7170001
r rf3072 3072_16_62280  n=16 data=62280  count=600  seed=7210001
r rf3072 3072_17_114581 n=17 data=114581 count=200  seed=7220001
echo done > logs/A.done
