. /tmp/claude-0/s/819529963963/scratchpad/rp/system/scripts/geo.sh
while pgrep -f "scripts/runBCD.sh" > /dev/null; do sleep 5; done
G18="packed_log=18 rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
# E: N = 2^18 (not a pinned circuit): the largest data size the patched Policy::new accepts under P_80
( run p80 n18max 28122751 1 "" $G18 data_words=227584 ) &
( run stock n18max 28122751 1 "" $G18 data_words=227584 ) &
wait
( run p80 n18mid 28122752 1 "" $G18 data_words=190000 ) &
( run p80 n18low 28122753 1 "" $G18 data_words=130000 ) &
wait
