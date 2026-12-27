# Consolidation check: the event "some unopened level-0 row has d_x <= 2" needs threshold 10 (circuits 1-7)
# resp. 8 (Theorem KS), one less than E_0. Same code as the reviewer's totals.py with the threshold changed.
import re, sys
sys.argv=[sys.argv[0]]
src=open("totals.py").read()
src=src.replace("P[(3072,1024,nmb,cap)],11)","P[(3072,1024,nmb,cap)],TH)").replace("total(cK,8192,1422,ks,9)","total(cK,8192,1422,ks,THK)")
for TH,THK in [(11,9),(10,8)]:
    print("== thresholds",TH,THK)
    exec(src,{"TH":TH,"THK":THK})
