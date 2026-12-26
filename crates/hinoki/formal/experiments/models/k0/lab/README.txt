k0 lab -- exact GF(2^128) stress test of (K0) / (K_x) for the Recovery stand-in.  See notes: ../../notes/k0-lab.md
k0lab.c      model used for E1-E5 (vectorised build; k0lab_scalar = same source before vectorisation, identical output: test/)
k0lab_b.c    k0lab.c + -bruteU (eliminate on all 32,256 U coordinates) + CLAIMREL check + '/name' override + COND line/-condonly
             (used for E6-E10; the COND line was added after the runs, cond_all.txt holds it for every job)
gen.py/gen2.py/gen3.py -> jobs.txt/jobs2.txt/jobs3.txt (one job per line: experiment, tag, arguments); runjob.sh / runjob2.sh
logs/<exp>/<tag>.log  one log per run;  logs/<exp>.log  concatenation per experiment
summ.py -> summary.tsv (one line per run), summary_all.txt (table + every non-default run)
kappa_positive.txt  every run with kappa_0 > 0;  cond_all.txt  conditions C1..C5 per job
negative_control.log  prefix of 40 words instead of 96: the full-U verification reports failures (the check is not vacuous)
build: gcc -O3 -march=native -o k0lab k0lab.c   (needs AVX-512 + VPCLMULQDQ)
example: ./k0lab_b -seed 1001 -full ; ./k0lab_b -seed 8001 -ov hz1=/hz0 -full ; ./k0lab_b -seed 1001 -bruteU -full
