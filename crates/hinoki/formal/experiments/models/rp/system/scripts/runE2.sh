. /tmp/claude-0/s/819529963963/scratchpad/rp/system/scripts/geo.sh
G18="packed_log=18 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
# E: N = 2^18 (not a pinned circuit): the largest data size the patched Policy::new accepts under P_80
run p80 n18max 28122751 1 "" $G18 data_words=227584
run stock n18max 28122751 1 "" $G18 data_words=227584
run p80 n18mid 28122752 1 "" $G18 data_words=190000
