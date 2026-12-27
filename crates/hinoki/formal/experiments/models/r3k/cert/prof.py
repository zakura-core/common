# prof.py -- circuits and profile parameters shared by grid.py, scan.py, final.py
def ceil_log2(x): return (x - 1).bit_length()
# (name, packed_log passed by the caller, data_words) : orchard test log (hyb/scope/logs/orchard_attrib.log)
CIRC = [("IronwoodJoinSplit<2> (pinned Recovery)", 15, 30916), ("OrchardRecovery", 16, 34525), ("SaplingRecovery", 16, 51931),
        ("payment key A", 16, 62280), ("IronwoodJoinSplit<5>", 17, 69332), ("payment key B", 17, 100656),
        ("key-switch validity", 17, 114581), ("key-switch authorization", 13, 3692)]
# per N: (nu = slice vectors, del = dim D1 bound, q1)   from Policy::new (x4-policy at 3,072 pads) and hyb-scope 4
PROF = {16: (63, 108, 28), 17: (64, 110, 28), 13: (80, 130, 33), 15: (61, 106, 28)}
