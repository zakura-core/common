#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
while [ ! -f $U/logs/variants.done ]; do sleep 20; done
while [ ! -f $U/logs/master.done ]; do sleep 20; done
for w in nf nfa; do
  cd $U/ws-$w
  B=$(CARGO_TARGET_DIR=$U/tgt-$w cargo test -p zakura-hinoki --release --lib --no-run 2>&1 | grep -o '/tmp/[^)]*deps/hinoki-[0-9a-f]*'); cp $B $U/bin/hinoki-beep-$w
  mkdir -p $U/exchange-$w; cp $U/exchange/stock-* $U/exchange-$w/
  (US_EXCHANGE=$U/exchange-$w US_WRITE=1 $U/bin/hinoki-beep-$w us_cross_protocol --nocapture) > $U/logs/beep_${w}_cross_write.log 2>&1
  # stock proofs under the variant verifier
  (US_EXCHANGE=$U/exchange-$w $U/bin/hinoki-beep-$w us_cross_protocol --nocapture) > $U/logs/beep_${w}_reads_stock.log 2>&1
  # variant proofs under the stock verifier
  (US_EXCHANGE=$U/exchange-$w $U/bin/hinoki-beep-stock us_cross_protocol --nocapture) > $U/logs/beep_stock_reads_${w}.log 2>&1
done
echo done > $U/logs/nf.done
