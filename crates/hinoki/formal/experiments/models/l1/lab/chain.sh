#!/bin/bash
cd /tmp/claude-0/s/819529963963/scratchpad/l1/lab
while pgrep -x xargs >/dev/null; do sleep 15; done
xargs -P 3 -L 1 ./runjob.sh < jobs_extra.txt
