#!/usr/bin/env python3
import re
J=[]
s=[8000]
def e8(tag,ov,extra=""):
    s[0]+=1; J.append(f"E8_characterise {tag}_s{s[0]} -tag {tag}_s{s[0]} -seed {s[0]} -ov {ov} {extra} -full")
e8("hz1_inv_hz0","hz1=/hz0"); e8("hz1_inv_hz0_b","hz1=/hz0"); e8("hz0_one","hz0=1"); e8("hz0_zero","hz0=0"); e8("hz_both_one","hz*=1"); e8("hz_both_zero","hz*=0")
e8("hz_one_zero","hz0=1,hz1=0"); e8("hz1_sq_hz0","hz1=^hz0"); e8("hz_sub2","hz*=sub2"); e8("hz_sub2_b","hz*=sub2"); e8("hz_sub4","hz*=sub4"); e8("hz_sub8","hz*=sub8")
e8("dz00_sq_inv_hz0","dz0.0=/hz0,dz0.0=^dz0.0"); e8("dz00_eq_hz0","dz0.0=@hz0"); e8("dz0_all_sq_hz0","dz0.*=^hz0"); e8("dz00_sq_hz0_dz01_sq_hz0","dz0.0=^hz0,dz0.1=^hz0")
e8("dz10_p2_hz0","dz1.0=p2@hz0"); e8("dz10_p3_hz0","dz1.0=p3@hz0"); e8("dz10_p4_hz0","dz1.0=p4@hz0"); e8("dz20_p4_hz0","dz2.0=p4@hz0"); e8("dz30_p4_hz0","dz3.0=p4@hz0"); e8("lz0_p4_hz0","lz0=p4@hz0")
e8("dg_qg_0","dg*=0,qg*=0"); e8("dg_lg_0","dg*=0,lg*=0"); e8("dg_qg_lg_0_b","dg*=0,qg*=0,lg*=0"); e8("dg456_qg_lg_0","dg4.*=0,dg5.*=0,dg6.*=0,qg*=0,lg*=0"); e8("dg0123_qg_lg_0","dg0.*=0,dg1.*=0,dg2.*=0,dg3.*=0,qg*=0,lg*=0")
e8("dg_qg_lg0_0","dg*=0,qg*=0,lg0=0"); e8("dg_lg_qg_but_one","dg*=0,lg*=0,qg*=0,qg0=rnd"); e8("dg_but_one_qg_lg","dg*=0,dg0.0=rnd,qg*=0,lg*=0"); e8("dg_but_dg5_qg_lg","dg*=0,dg5.0=rnd,qg*=0,lg*=0"); e8("dg_but_dg3_qg_lg","dg*=0,dg3.0=rnd,qg*=0,lg*=0")
e8("dg456_0","dg4.*=0,dg5.*=0,dg6.*=0"); e8("dg3456_qg_lg_0","dg3.*=0,dg4.*=0,dg5.*=0,dg6.*=0,qg*=0,lg*=0"); e8("dg56_0","dg5.*=0,dg6.*=0"); e8("dg5_0_fg4_0","dg5.*=0,fg4=0")
e8("fg6_0","fg6=0"); e8("fg5_0_b","fg5=0"); e8("fg5_0_x6_0","fg5=0,x6=0"); e8("fg5_fg4_0","fg5=0,fg4=0"); e8("fg4_0_dg5_but_one","fg4=0,dg5.*=0,dg5.0=rnd")
e8("lz_zero","lz*=0"); e8("lz0_zero","lz0=0"); e8("lz_one","lz*=1"); e8("lz_equal_sw0","lz1=@lz0,sw=0")
e8("hz_zero_lz_zero","hz*=0,lz*=0"); e8("hz_zero_dz0_zero","hz*=0,dz0.*=0"); e8("dz_zero_lz_zero","dz*=0,lz*=0"); e8("dz_zero_hz_zero","dz*=0,hz*=0"); e8("dz_zero_hz0_zero","dz*=0,hz0=0")
e8("allz_sub2_b","allz=sub2"); e8("allz_sub4_b","allz=sub4"); e8("allz_sub4_c","allz=sub4"); e8("allz_one","allz=1"); e8("dz_hz_equal","dz*=@dz0.0,hz*=@dz0.0"); e8("dz_lz_equal","dz*=@dz0.0,lz*=@dz0.0"); e8("hz_lz_equal","hz*=@hz0,lz*=@hz0"); e8("lz_eq_hz","lz0=@hz0,lz1=@hz1")
# E9: simple specialisations on the adversarial position families and on random positions
seen=set()
for line in open("jobs.txt"):
    if not line.startswith("E2_positions"): continue
    p=line.split(); tag=p[1]; fam=re.sub(r"_s\d+$","",tag)
    if fam in seen: continue
    seen.add(fam)
    args=" ".join(p[4:-1])   # after "-tag tag": "-seed N ..." without trailing -full
    J.append(f"E9_special_x_positions {fam}__x1g1 -tag {fam}__x1g1 {args} -ov x*=1,allg=1 -full")
    J.append(f"E9_special_x_positions {fam}__dz0 -tag {fam}__dz0 {args} -ov dz*=0 -full")
for sd in range(9001,9016):
    J.append(f"E9_special_x_positions rnd{sd}__x1g1 -tag rnd{sd}__x1g1 -seed {sd} -ov x*=1,allg=1 -full")
    J.append(f"E9_special_x_positions rnd{sd}__x0g1 -tag rnd{sd}__x0g1 -seed {sd} -ov x*=0,x0=1,allg=1 -full")
open("jobs3.txt","w").write("\n".join(J)+"\n"); print(len(J))
