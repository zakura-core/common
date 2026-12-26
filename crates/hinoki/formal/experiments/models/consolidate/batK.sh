#!/bin/bash
# each config: (1) gamma0=0 with K check on a Theorem-F column set; (2) same seed, q random, gamma0 random: pad rank and message-space rank
run(){ echo "### $*"; ./rk "$@" -g0z -KF | grep -E "PAD|KCHECK \(|D:|D1:" ; ./rk "$@" -msg | grep -E "PAD|MSG" | sed 's/^/   [q rnd, gamma0 rnd]/'; }
for s in 41 42 43 44 45 46 47 48; do run -seed $s; done
run -seed 23 -p0 0-6 -x1 0 -x0 7
run -seed 24 -p0 0-3 -x1 0
run -seed 25 -p1 2,3 -p0 17 -x0 18
run -seed 26 -p0 8000-8007
run -seed 27 -p0 8000-8006 -x0 8007
run -seed 28 -p1 0 -p0 3 -x0 5
run -seed 29 -p0 17-23 -p1 3 -x1 2 -x0 16
run -seed 30 -p0 0-36 -x1 1
run -seed 34 -p1 0-27 -x1 28
run -seed 35 -p0 32-38,40-46 -p1 4,5 -x1 6 -x0 39
run -seed 33 -A 30720
run -seed 31 -A 3072
run -seed 32 -A 3200
run -seed 36 -A 3328
run -seed 37 -A 4096
