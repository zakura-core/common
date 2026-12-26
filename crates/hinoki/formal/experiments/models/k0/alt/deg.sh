#!/bin/bash
flt(){ grep -E "###|nc rows|FAIL|ZERO|scalar|O_s|leading|K0|\(A\)|all 252"; }
for d in hpin_eq hpin_inv x6_one x6_zero x3_one x0_one c5fail c4fail c0fail; do ./k0alt -seed 301 -cols 1 -deg $d | flt; done
for f in 0 1 2 3 4 5; do for n in 1 2; do ./k0alt -seed 302 -cols 1 -dup $f $n | flt; done; done
./k0alt -seed 302 -cols 1 -dup 4 3 | flt
./k0alt -seed 302 -cols 1 -dup 6 1 | flt
