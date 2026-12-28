#!/bin/bash
for p0 in sub:6:53 sub:6:52 sub:6:50 sub:6:48 sub:6:40 sub:5:32 sub:5:30 sub:5:28 sub:4:16 lo:32 lo:48 rng:64:58 rng:4032:58 aff:6:58 aff:6:54 aff:7:58 mul:3:58 mul:7:58 top:58; do ./rc13 mode=pos seed=840000 trials=100 pos0=$p0 pos1=rand u=1 direct=0 | tail -1 | cut -c1-140; done
