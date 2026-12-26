#!/bin/bash
# forced-position configurations: name|p0|p1
run(){ name=$1; p0=$2; p1=$3; for sp in pad U; do echo "=== $name p0=$p0 p1=$p1 space=$sp"; ./exc -seed $4 -space $sp -hi -p0 "$p0" -p1 "$p1" | grep -v "opened level" | cut -c1-900; done; }
run C1 5 - 11
run C2 - 1 12
run C3 - 0 13
run C4 17 2 14
run C5 17 - 15
run C6 - 2,3 16
run C7 8000-8006 - 17
run C8 8000-8007 - 18
run C9 17,25 2 19
run C10 - 2 20
run C11 33 4,5,6 21
run C12 0-6 - 22
run C13 3 0 23
run C14 9 2 24
run C17 17-23 3 25
run C18 33,41 4,5 26
