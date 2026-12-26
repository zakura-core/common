#!/bin/bash
# Round-3 battery. Run from crates/hinoki/formal/experiments/rank.
B=./target/release/hinoki-rank-experiment
L=logs
i(){ $B mode=r3-inst "$@" 2>&1; }
# (iv) baseline: synthetic random instances
i seed=3400 trials=40 > $L/r3_baseline_qzero_seed3400.log
i seed=3401 trials=10 q=random > $L/r3_baseline_qrandom_seed3401.log
# (i) specialisations
{ i seed=3410 trials=30 fold0=bbbb; i seed=3411 trials=30 fold1=bbb; } > $L/r3_spec_boolean_one_level_seed3410.log
i seed=3412 trials=60 fold0=bbbb fold1=bbb > $L/r3_spec_boolean_all_folds_seed3412.log
{ for f in "fold0=1111 fold1=111" "fold0=0000 fold1=000" "fold0=1000 fold1=000"; do
    i seed=3420 trials=2 $f gamma=g0one; i seed=3421 trials=2 $f gamma=unit; i seed=3422 trials=2 $f deep=dom; i seed=3423 trials=2 $f deep=zero; i seed=3424 trials=2 $f deep=one; i seed=3425 trials=2 $f q=random
  done; } > $L/r3_spec_gamma_deep_seed3420.log
{ for sc in pads lane:0 mixfirst mixlast mixrand l0lane:15; do i seed=3430 trials=2 scales=$sc; i seed=3431 trials=2 scales=$sc fold0=1111 fold1=111; done; } > $L/r3_spec_scales_seed3430.log
# (iii) adversarial positions, real pad selection
{ i seed=3500 pos0=0
  for k in 1 2 3 4 5 6 7 8; do i seed=350$k pos0=0-8*$k; done
  for k in 6 7 8; do i seed=351$k pos0=8-16*$k; done
  i seed=3520 pos0=0-8*3 pos1=0; i seed=3521 pos0=8-16*3 pos1=1; i seed=3522 pos0=16-32*5 pos1=2.3; i seed=3523 pos0=0-16*7 pos1=1; i seed=3524 pos0=8-16*7 pos1=0
  i seed=3525 pos0=0-8*7+8-16*7; i seed=3526 pos1=0.1; i seed=3527 pos1=1; i seed=3528 pos1=2
  i seed=3530 pos0=0-37*37; i seed=3531 fill0=0-64; i seed=3532 fill0=0-128; i seed=3533 fill0=128-256; i seed=3534 fill0=0-2048; i seed=3535 fill0=2048-4096; i seed=3536 fill0=65536-65600; i seed=3537 fill0=all%4096:5
  i seed=3540 pos1=0-28*28; i seed=3541 fill1=0-32; i seed=3542 fill1=16-48; i seed=3543 fill1=0-256; i seed=3544 fill1=256-512; i seed=3545 fill1=32768-32800; i seed=3546 fill1=all%2048:3
  i seed=3550 fill0=0-64 fill1=0-32; i seed=3551 fill0=0-128 fill1=0-256; i seed=3552 pos0=0-32*31
} > $L/r3_adv_positions_seed3500.log
# (iii) adversarial pad selections
{ i seed=3600 pi=uniform trials=2
  for c in 8 4 3 2; do i seed=361$c pi=fewpads:$c trials=2; done
  for c in 1 2; do i seed=362$c pi=blocks:$c trials=2; done
  i seed=3630 pi=collide trials=2; i seed=3631 pi=lane:16; i seed=3632 pi=l1lane; i seed=3633 pi=lane:2; i seed=3634 pi=notlane:16
  i seed=3640 pi=collide fold0=1111 fold1=111; i seed=3641 pi=fewpads:4 fold0=1111 fold1=111; i seed=3642 pi=collide fill0=0-128 fill1=0-256
  i seed=3650 pi=into:0:126; i seed=3651 pi=into:0:127; i seed=3652 pi=into:0:128; i seed=3653 pi=into:5:127
  i seed=3654 pos0=0-8*6 pi=into:0:30; i seed=3655 pos0=0-8*6 pi=into:0:31; i seed=3656 pos0=0-8*5 pi=into:0:47; i seed=3657 pos0=0-8*5 pi=into:0:46
  i seed=3658 pos0=0-8*7 pi=into:0:14; i seed=3659 pos0=0-8*7 pi=into:0:15
  i seed=3660 pos0=0-32*31 pi=below:512:11; i seed=3661 pos0=0-32*31 pi=below:512:12
  i seed=3662 pos1=0 pi=below:16:14; i seed=3663 pos1=0 pi=below:16:15; i seed=3664 pi=below:16:16
  i seed=3665 pi=into:0:1; i seed=3666 pi=into:0:8 pos0=0
} > $L/r3_adv_pads_seed3600.log
echo done > /tmp/claude-0/s/819529963963/scratchpad/hall/lab/battery.done
