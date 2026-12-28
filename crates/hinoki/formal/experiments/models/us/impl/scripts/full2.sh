#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
cd $U/ws-h
(US_FULL_STRIDE=16 US_FULL_FUZZ=3000 US_OTHER_FIXTURES=$U/fixtures-stock $U/bin/hinoki-full-hybrid us_attack_full_layered us_attack_full_aligned us_attack_full_known --nocapture) > $U/logs/full_hybrid_others.log 2>&1
cd $U/ws-s
(US_FULL_STRIDE=8 US_FULL_FUZZ=2000 US_OTHER_FIXTURES=$U/fixtures-hybrid $U/bin/hinoki-full-stock us_attack_full_words --nocapture) > $U/logs/full_stock_words.log 2>&1
(US_FULL_STRIDE=32 US_FULL_FUZZ=1000 US_OTHER_FIXTURES=$U/fixtures-hybrid $U/bin/hinoki-full-stock us_attack_full_layered us_attack_full_aligned us_attack_full_known --nocapture) > $U/logs/full_stock_others.log 2>&1
echo done > $U/logs/full.done
