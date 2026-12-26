#!/bin/bash
# consolidation re-runs of the reviewer's model kr.c (rebuilt from source here), all 32,256 U columns
./kr -seed 901 -src
./kr -seed 902 -src -pos0 131035-131071 -pos1 65508-65535
./kr -seed 903 -src -pos0 0-15,65536-65556 -pos1 0-13,32768-32781
./kr -seed 904 -src -pos0 5,13,21,29,37,45,53,61,69,77,85,93,101,109,117,125,133,141,149,157,165,173,181,189,197,205,213,221,229,237,245,253,261,269,277,285,293 -pos1 0-27
./kr -seed 905 -mode ce2
./kr -seed 906 -mode c3
