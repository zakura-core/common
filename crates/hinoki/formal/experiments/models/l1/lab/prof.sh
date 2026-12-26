cd /tmp/claude-0/s/819529963963/scratchpad/l1/lab
( time ./l1lab -tag p0 -cseed 11 -posseed 5 -hi -nopred >/dev/null ) 2>&1 | grep user
( time ./l1lab -tag p0 -cseed 11 -posseed 5 -hi >/dev/null ) 2>&1 | grep user
( time ./l1lab -tag p0 -cseed 11 -posseed 5 -hi -pseeds 3 >/dev/null ) 2>&1 | grep user
