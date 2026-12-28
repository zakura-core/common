#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
$U/scripts/beep_queue.sh ws-h tgt-h hybrid
$U/scripts/beep_queue.sh ws-s tgt-s stock
for v in "ws-h tgt-h hybrid" "ws-s tgt-s stock"; do set -- $v; cd $U/$1; (US_EXCHANGE=$U/exchange $U/bin/hinoki-beep-$3 us_cross_protocol --nocapture) > $U/logs/beep_$3_cross_read.log 2>&1; done
echo done > $U/logs/master.done
