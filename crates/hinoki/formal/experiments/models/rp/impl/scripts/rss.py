# peak resident set of one harness process (x5-time, 3 openings), per build and geometry; ru_maxrss of the child
import subprocess, resource, os, sys
R = sys.argv[1]
L = "rates=6,8 slacks=14,10 query_work=18 second_fold_log=3"
geos = {"2^13 3692": "packed_log=13 rates=4,7 slacks=12,11 query_work=13 second_fold_log=3 data_words=3692",
        "2^16 30916": f"packed_log=15 {L} data_words=30916", "2^16 62280": f"packed_log=16 {L} data_words=62280",
        "2^17 114581": f"packed_log=17 {L} data_words=114581"}
env = dict(os.environ, RAYON_NUM_THREADS="2")
for g, cfg in geos.items():
    out = []
    for b in ("2048", "3072", "p"):
        best = []
        for rep in range(2):
            pid = os.fork()
            if pid == 0:
                subprocess.run([f"{R}/tgt-h{b}/release/hinoki-rank-experiment", "mode=x5-time", *cfg.split(), "seed=9301", "trials=3", "dump=0"], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                print(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, flush=True); os._exit(0)
            os.waitpid(pid, 0)
        out.append(b)
    print("##", g, flush=True)
