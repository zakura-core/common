#!/bin/bash
# rp-hybrid: honest and forced transcripts of the executing prover under rule P_80 (scratch build), own rank checker on every dump.
H=/tmp/claude-0/s/819529963963/scratchpad/rp/hybrid
B=$H/tgt-p80/release/hinoki-rank-experiment
export RAYON_NUM_THREADS=2
run() { # tag kappa seed ntrials nforce forcelist args...
  tag=$1; kappa=$2; seed=$3; nt=$4; nfo=$5; force=$6; shift 6
  for t in $(seq 0 $((nt-1))); do
    fa=""; if [ $t -lt $nfo ]; then fa="force=$force force_trials=1"; fi
    d=$H/dump/$tag; mkdir -p $d
    $B mode=x5-run "$@" seed=$seed trials=1 first=$t dump=1 out=$d $fa >> $H/logs/run/$tag.rust.log 2>&1
    echo "EXIT $? trial $t" >> $H/logs/run/$tag.rust.log
    ls $d/*.bin 2>/dev/null | xargs -P 2 -I{} sh -c "$H/c/rk {} 1280 $kappa > $H/logs/rk/${tag}_\$(basename {} .bin).log 2>&1; rm -f {}"
    rm -f $d/*.hdr
  done
}
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
run ks13 0 9101 20 2 low,low0,alias0,alias1,octet,block,coset,fibre,lo15of16,rnd15of16,lo63of64,rnd7of8+l1,lo15of16+l1 $KS
run js2_16 84 9201 12 1 low,alias1,octet,block,coset,fibre,lo15of16+l1,rnd7of8+l1 packed_log=15 data_words=30916
run pay_16 84 9301 8 1 low,alias1,coset,fibre packed_log=15 data_words=62280
run ksv_17 86 9401 14 1 low,alias1,octet,block,coset,fibre,lo15of16+l1,rnd7of8+l1 packed_log=15 data_words=114581
run js5_17 86 9501 6 1 low,alias1,coset packed_log=15 data_words=69332
echo done > $H/logs/queue.done
