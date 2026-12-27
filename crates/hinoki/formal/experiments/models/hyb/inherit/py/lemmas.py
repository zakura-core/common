# hyb-inherit: own exhaustive / randomized checks of Lemma P, Lemma T and Theorem R+ (t100-lvl0.md section 3)
# over small prime fields. Exact counting; a violation prints VIOLATION.
import itertools, random, math, sys
random.seed(20261227)
def rank(M, p):
    M = [r[:] for r in M]; rk = 0; rows = len(M); cols = len(M[0]) if rows else 0
    for c in range(cols):
        piv = None
        for r in range(rk, rows):
            if M[r][c] % p: piv = r; break
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p-2, p)
        M[rk] = [(v*inv) % p for v in M[rk]]
        for r in range(rows):
            if r != rk and M[r][c] % p:
                f = M[r][c]; M[r] = [(a - f*b) % p for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk
viol = 0; tests = 0; tight = 0
def check_counts(cnt, k, dom, tag):
    # cnt[c] = number of m with corank exactly c ; need #(corank>=d) <= C(k,d) dom^(k-d)
    global viol, tests, tight
    for d in range(1, k+1):
        n = sum(cnt[d:]); b = math.comb(k, d) * dom**(k-d)
        tests += 1
        if n > b: viol += 1; print("VIOLATION", tag, d, n, b)
        if n == b: tight += 1
# Lemma P: all W for small (p,k), m uniform on F^k (r=1/p) and on (F\{0})^k (r=1/(p-1))
def lemmaP(p, k, allW=True, nW=0):
    doms = [list(range(p)), list(range(1, p))]
    it = itertools.product(range(p), repeat=k*k) if allW else (tuple(random.randrange(p) for _ in range(k*k)) for _ in range(nW))
    nWs = 0
    for flat in it:
        W = [list(flat[i*k:(i+1)*k]) for i in range(k)]; nWs += 1
        for dom in doms:
            if len(dom) < 1: continue
            cnt = [0]*(k+1)
            for m in itertools.product(dom, repeat=k):
                Mx = [W[i][:] for i in range(k)]
                for i in range(k): Mx[i][i] = (Mx[i][i] + m[i]) % p
                cnt[k - rank(Mx, p)] += 1
            check_counts(cnt, k, len(dom), ("P", p, k, flat))
    return nWs
for (p, k, allW, nW) in [(2,1,1,0),(2,2,1,0),(2,3,1,0),(3,1,1,0),(3,2,1,0),(5,2,1,0),(7,2,1,0),(3,3,1,0),(2,4,0,3000),(5,3,0,1500),(7,3,0,300),(3,4,0,400)]:
    n = lemmaP(p, k, bool(allW), nW); print("Lemma P  p=%d k=%d  W's: %d (%s)  cumulative tests %d violations %d tight %d" % (p, k, n, "all" if allW else "random", tests, viol, tight)); sys.stdout.flush()
# Lemma T: row i of W is an arbitrary function of m_1..m_{i-1}; m_i uniform on F or F\{0}
def lemmaT(p, k, ntab):
    for _ in range(ntab):
        for dom in (list(range(p)), list(range(1, p))):
            tabs = [dict() for _ in range(k)]
            cnt = [0]*(k+1)
            for m in itertools.product(dom, repeat=k):
                Mx = []
                for i in range(k):
                    key = m[:i]
                    if key not in tabs[i]: tabs[i][key] = [random.randrange(p) for _ in range(k)]
                    row = tabs[i][key][:]; row[i] = (row[i] + m[i]) % p; Mx.append(row)
                cnt[k - rank(Mx, p)] += 1
            check_counts(cnt, k, len(dom), ("T", p, k))
for (p, k, n) in [(2,2,300),(2,3,300),(2,4,200),(3,2,300),(3,3,300),(5,2,300),(5,3,60),(3,4,40)]:
    lemmaT(p, k, n); print("Lemma T  p=%d k=%d  random adaptive tables: %d  cumulative tests %d violations %d tight %d" % (p, k, n, tests, viol, tight)); sys.stdout.flush()
# adversarial Lemma T: w_i chosen to cancel the diagonal wherever possible (w_i = -m_{i-1} e_i etc.)
for p in (2,3,5):
    for k in (2,3,4):
        if p**k > 700: continue
        for dom in (list(range(p)), list(range(1,p))):
            cnt = [0]*(k+1)
            for m in itertools.product(dom, repeat=k):
                Mx = []
                for i in range(k):
                    row = [0]*k
                    if i > 0: row[i] = (-m[i-1]) % p; row[i-1] = 1
                    row[i] = (row[i] + m[i]) % p; Mx.append(row)
                cnt[k - rank(Mx, p)] += 1
            check_counts(cnt, k, len(dom), ("Tadv", p, k))
print("Lemma T adversarial chains done; cumulative tests %d violations %d" % (tests, viol))
# Theorem R+: clusters {pad j} u pi^-1(j); column j of Phi*G = Phi[:,j] + sum_{pos in cluster} s(pos) Phi[:,pos]; scales uniform on F\{0}.
def thmR(p, ncl, sizes, nrows, ninst):
    global viol, tests, tight
    for _ in range(ninst):
        cl = []; col = 0
        for j in range(ncl):
            c = list(range(col, col + 1 + sizes[j])); col += 1 + sizes[j]; cl.append(c)   # c[0] the pad coordinate
        Phi = [[random.randrange(p) for _ in range(col)] for _ in range(nrows)]
        if random.random() < 0.5:   # structured: make some columns equal / zero to provoke losses
            for r in Phi:
                r[cl[0][0]] = 0
                if len(cl) > 1 and len(cl[1]) > 1: r[cl[1][1]] = r[cl[0][-1]]
        # transversal: one coordinate per cluster, random choice (pad or mixed)
        Sig = [random.choice(c) for c in cl]
        k = rank([[r[s] for s in Sig] for r in Phi], p)
        mixed = [x for c in cl for x in c[1:]]
        cnt = [0]*(k+2); tot = 0
        for s in itertools.product(range(1, p), repeat=len(mixed)):
            sc = dict(zip(mixed, s))
            G = [[(r[c[0]] + sum(sc[x]*r[x] for x in c[1:])) % p for c in cl] for r in Phi]
            loss = max(0, k - rank(G, p)); cnt[loss] += 1; tot += 1
        for d in range(1, k+1):
            n = sum(cnt[d:]); tests += 1
            # n/tot <= C(k,d) (1/(p-1))^d
            if n * (p-1)**d > math.comb(k, d) * tot: viol += 1; print("VIOLATION R+", p, d, n, tot, k)
            if n * (p-1)**d == math.comb(k, d) * tot: tight += 1
for (p, ncl, sizes, nrows, ninst) in [(3,3,[1,2,1],3,400),(3,4,[1,1,2,1],4,150),(5,3,[1,2,1],3,150),(5,3,[2,1,1],2,150),(7,3,[1,1,1],3,150),(7,2,[2,1],2,150),(5,4,[1,1,1,1],4,60)]:
    thmR(p, ncl, sizes, nrows, ninst); print("Theorem R+  p=%d clusters=%d sizes=%s rows=%d instances=%d  cumulative tests %d violations %d tight %d" % (p, ncl, sizes, nrows, ninst, tests, viol, tight)); sys.stdout.flush()
print("TOTAL tests %d violations %d tight %d" % (tests, viol, tight))
