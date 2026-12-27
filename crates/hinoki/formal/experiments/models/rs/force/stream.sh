#!/bin/bash
# honest random transcripts in small chunks; each chunk leaves one SUMMARY line. stop when logs/STOP exists.
cd /tmp/claude-0/s/819529963963/scratchpad/rs/force
id=$1
h(){ [ -e logs/STOP ] && exit 0; ./forceH n=$1 data=$2 seed=$3 count=$4 panel=16 > logs/h/h_$1_$2_$3.log 2> /dev/null; }
case $id in
 A) for c in $(seq 0 49); do h 13 3692 $((1000000+100*c)) 100; done;;
 B) for c in $(seq 0 49); do h 13 3692 $((2000000+100*c)) 100; done;;
 C) for c in $(seq 0 6); do h 17 114581 $((2600000+10*c)) 10; h 17 69332 $((2200000+10*c)) 10; h 17 100656 $((2500000+10*c)) 10; done
    for c in $(seq 0 49); do h 13 3692 $((3000000+100*c)) 100; done;;
 D) for c in $(seq 0 9); do h 16 30916 $((2000000+25*c)) 25; h 16 62280 $((2100000+25*c)) 25; h 16 34525 $((2300000+25*c)) 25; h 16 51931 $((2400000+25*c)) 25; done
    for c in $(seq 0 49); do h 13 3692 $((4000000+100*c)) 100; done;;
esac
case $id in
 E) for c in $(seq 0 49); do h 13 3692 $((5000000+100*c)) 100; done;;
 F) for c in $(seq 0 9); do h 16 51931 $((2450000+25*c)) 25; h 16 34525 $((2350000+25*c)) 25; h 16 62280 $((2150000+25*c)) 25; h 16 30916 $((2050000+25*c)) 25; done;;
 G) for c in $(seq 0 49); do h 13 3692 $((6000000+100*c)) 100; done;;
esac
