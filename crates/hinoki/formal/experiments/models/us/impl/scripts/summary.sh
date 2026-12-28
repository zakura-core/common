#!/bin/bash
U=/tmp/claude-0/s/819529963963/scratchpad/us/impl
cd $U/logs
echo "== accepted mutants anywhere (lines with ACCEPTED) =="; grep -l ACCEPTED *.log 2>/dev/null; grep -h ACCEPTED *.log | sort | uniq -c | cut -c1-200 | head -20
for v in hybrid stock; do
 echo "== BEEP level, $v =="
 grep -h 'USATT multiproof\|USATT hash\|USATT bound' beep_${v}_commit.log
 grep -h 'USATT statement' beep_${v}_statement.log
 grep -h 'USATT structural' beep_${v}_structural.log
 grep -h 'USATT regrind' beep_${v}_regrind.log | cut -c1-140
 grep -h 'USATT bitflips' beep_${v}_bitflips_*.log | sed 's/ (level,label).*//'
 grep -h 'USATT fuzz' beep_${v}_fuzz_*.log | sed 's/ per_kind.*//'
 grep -h 'USATT sizes' beep_${v}_sizes.log
 grep -h 'EXIT\|test result' beep_${v}_*.log | sort | uniq -c
done
echo "== cross =="; grep -h 'USATT cross' beep_*_cross_read.log beep_*reads*.log 2>/dev/null | cut -c1-420
echo "== full =="; grep -h 'USFULL' full_*.log 2>/dev/null | grep -v 'file=' | cut -c1-260
grep -h 'test result' full_*.log 2>/dev/null
echo "== orchard =="; grep -h USORCH orchard_*attack.log 2>/dev/null
