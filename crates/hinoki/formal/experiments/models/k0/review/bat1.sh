#!/bin/bash
# G1/G3: full-U exact runs
./kr -seed 2 -src -pos0 0-36 -pos1 0-27
./kr -seed 3 -src -pos0 8000-8007,20000-20028 -pos1 1000-1027
./kr -seed 4 -src -pos0 0,2048,4096,6144,8192,10240,12288,14336,16384,18432,20480,22528,24576,26624,28672,30720,32768,34816,36864,38912,40960,43008,45056,47104,49152,51200,53248,55296,57344,59392,61440,63488,65536,67584,69632,71680,73728 -pos1 0,256,512,768,1024,1280,1536,1792,2048,2304,2560,2816,3072,3328,3584,3840,4096,4352,4608,4864,5120,5376,5632,5888,6144,6400,6656,6912
./kr -seed 5 -mode ce1
./kr -seed 6 -mode ce2
./kr -seed 6 -mode ce2,fg6z
./kr -seed 7 -mode c1
./kr -seed 8 -mode c3
./kr -seed 9 -mode c4
./kr -seed 10 -mode fg6z
./kr -seed 11 -mode hdronly
./kr -seed 12 -mode hdronly -pos0 0-36 -pos1 0-27
./kr -seed 13 -mode allfg0
./kr -seed 14 -src -mode witness
./kr -seed 15 -src -mode witness -pos0 0-36 -pos1 0-27
./kr -seed 16 -src -mode Cfail0
./kr -seed 17 -src -mode deep2eq
./kr -seed 18 -src -mode deepinv
./kr -seed 19 -src -mode deepeq
./kr -seed 20 -src -mode xbool
