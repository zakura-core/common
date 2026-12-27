for a in "3072 1024 270 84" "3072 1024 406 84" "3072 1024 487 84" "3072 1024 488 84"; do python3 match.py $a 11; done > match16.log 2>&1 &
for a in "3072 1024 542 86" "3072 1024 787 86"; do python3 match.py $a 11; done > match17a.log 2>&1 &
for a in "3072 1024 896 86" "3072 1040 896 110"; do python3 match.py $a 11; done > match17b.log 2>&1 &
wait
