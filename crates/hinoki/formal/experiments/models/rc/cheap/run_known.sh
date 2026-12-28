#!/bin/bash
# every known failing position pair (20 of rp-ks13, 5 of the reviewer's grid), at the original challenge point and 3 fresh ones
while read s p0 p1; do for cs in -1 1 2 3; do ./rc13 mode=pos $s $p0 $p1 cseed=$cs u=1 v=1 | grep "^POS"; done; done < known_failing.txt
