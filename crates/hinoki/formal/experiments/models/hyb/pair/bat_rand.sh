#!/bin/bash
export OMP_NUM_THREADS=2
for s in $(seq $1 $2); do echo "### rkp -seed $s"; ./rkp -seed $s | grep -E "xseed|PAD:|U \(|ROW|PAIR|HIST|SUMMARY"; done
