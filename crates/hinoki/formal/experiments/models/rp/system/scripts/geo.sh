R=/tmp/claude-0/s/819529963963/scratchpad/rp/system
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
JS="packed_log=15 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=30916"
ORC="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=34525"
SAP="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=51931"
PAY="packed_log=16 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=62280"
K69="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=69332"
P100="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=100656"
KSV="packed_log=17 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3 data_words=114581"
L=$R/logs
export RAYON_NUM_THREADS=1
# run <build> <tag> <seed> <trials> <force> <geometry...>
run(){ b=$1; tag=$2; seed=$3; n=$4; force=$5; shift 5; $R/tgt-$b/release/hinoki-rank-experiment mode=x6-run "$@" seed=$seed trials=$n q=zero force=$force force_trials=1 > $L/x6_${b}_$tag.log 2>&1; echo "EXIT $?" >> $L/x6_${b}_$tag.log; }
