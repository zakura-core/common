#!/bin/bash
# rp-hybrid queue 2 (trimmed after the machine load was seen): honest transcripts under rule P_80, own rank checker on every dump;
# forced position sets on the first trial of the main data size of each N.
H=/tmp/claude-0/s/819529963963/scratchpad/rp/hybrid
B=$H/tgt-p80/release/hinoki-rank-experiment
export RAYON_NUM_THREADS=2
run() { # tag kappa seed first last forcelist(or -) args...
  tag=$1; kappa=$2; seed=$3; t0=$4; t1=$5; force=$6; shift 6
  for t in $(seq $t0 $t1); do
    fa=""; if [ $t -eq $t0 ] && [ "$force" != "-" ]; then fa="force=$force force_trials=1"; fi
    d=$H/dump/$tag; mkdir -p $d
    $B mode=x5-run "$@" seed=$seed trials=1 first=$t dump=1 out=$d $fa >> $H/logs/run/$tag.rust.log 2>&1
    echo "EXIT $? trial $t" >> $H/logs/run/$tag.rust.log
    for f in $d/*.bin; do [ -f "$f" ] && echo "$f"; done | xargs -P 2 -I{} sh -c "$H/c/rk {} 1280 $kappa > $H/logs/rk/${tag}_\$(basename {} .bin).log 2>&1; rm -f {}"
  done
}
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
run js5_17 86 9501 0 3 - packed_log=15 data_words=69332
run pay_17 86 9511 0 3 - packed_log=15 data_words=100656
run ksv_17b 86 9401 4 11 - packed_log=15 data_words=114581
echo done > $H/logs/queue3.done
