#!/bin/bash
# circuits 1-7 (B, kappa), rule P_80; extremes for the data-size-free statements; cross-check of Theorem P (kmax 128 / 96); rw = 64 for information
for bk in "242 84" "270 84" "406 84" "487 84" "488 84" "542 86" "787 86" "896 86" "1000 86"; do python3 match_p.py $bk 80 3; done
echo "--- cross-check of rs-mixer Theorem P table (kmax = 128 / 96 / 29, rw = 80 and 64)"
for bk in "242 128" "487 128" "542 96" "896 96" "29 29"; do python3 match_p.py $bk 80 1; python3 match_p.py $bk 64 1; done
