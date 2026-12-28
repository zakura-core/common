R=/tmp/claude-0/s/819529963963/scratchpad/rp/impl
L="rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
KS="packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692"
JS="packed_log=15 $L data_words=30916"
ORC="packed_log=16 $L data_words=34525"
SAP="packed_log=16 $L data_words=51931"
PAY="packed_log=16 $L data_words=62280"
K69="packed_log=17 $L data_words=69332"
P100="packed_log=17 $L data_words=100656"
KSV="packed_log=17 $L data_words=114581"
BINP=$R/tgt-hp/release/hinoki-rank-experiment
BIN3=$R/tgt-h3072/release/hinoki-rank-experiment
BIN2=$R/tgt-h2048/release/hinoki-rank-experiment
