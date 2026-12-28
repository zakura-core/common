#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
while [ ! -f $U/logs/master.done ]; do sleep 20; done
for v in "ws-h hybrid stock" "ws-s stock hybrid"; do set -- $v
  cd $U/$1
  (US_FULL_STRIDE=2 US_FULL_FUZZ=6000 US_OTHER_FIXTURES=$U/fixtures-$3 $U/bin/hinoki-full-$2 us_attack_full_words --nocapture) > $U/logs/full_$2_words.log 2>&1
  (US_FULL_STRIDE=16 US_FULL_FUZZ=3000 US_OTHER_FIXTURES=$U/fixtures-$3 $U/bin/hinoki-full-$2 us_attack_full_layered us_attack_full_aligned us_attack_full_known --nocapture) > $U/logs/full_$2_others.log 2>&1
done
echo done > $U/logs/full.done
