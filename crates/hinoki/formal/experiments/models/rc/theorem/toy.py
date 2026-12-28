#!/usr/bin/env python3
"""Exact check of the rejection theorem (Theorem REJ of rc-theorem.md) on a finite toy model.

Toy protocol over GF(2) with the same shape as Hinoki's clear view in the ideal-transcript game:
  witness data   D in F^A (A = 3), inner mask U (one bit, Pr[U=1] = 1/2 + delta: models eps_pre),
  pre coins      c = (c0, c1) uniform,
  pre message    a = D[c0] + U                       (masked evaluation; S_pre: a uniform)
  claim          q = (c0, a if MSG else c1, 1), t = <q, D>     (q_A = 1; MSG: q depends on a prover message)
  compact pads   r in F^P (P = 2) uniform, mixer pi: data word i -> pad pi(i) (part of the datum)
  message        m = iota(D) + G r,  m[p] = r_p, m[P+i] = D_i + r_{pi(i)}
  datum          omega = (pi, S), S a 2-subset of the N = 5 coordinates (the opened positions), uniform
  view rows      V = unit functionals of S
  view           z = (c, a, omega, Y),  Y = V m.
  (CV)(omega,q): V iota(ker q) inside V G(F^P).
Checked prover: repeat attempts until Good(z); cap R; at the cap output BOT.
Everything is enumerated with exact rationals; no sampling.
"""
import itertools, sys
from fractions import Fraction as Fr
from collections import defaultdict

A, P = 3, 2
N = P + A
SUBS = list(itertools.combinations(range(N), 2))
PIS = list(itertools.product(range(P), repeat=A))
OMEGAS = [(pi, S) for pi in PIS for S in SUBS]
DS = list(itertools.product((0, 1), repeat=A))
RS = list(itertools.product((0, 1), repeat=P))
CS = list(itertools.product((0, 1), repeat=2))

def msg(D, r, pi):
    return tuple(r) + tuple(D[i] ^ r[pi[i]] for i in range(A))

def view(m, S):
    return tuple(m[j] for j in S)

def dot(u, v):
    return sum(x & y for x, y in zip(u, v)) & 1

_cv = {}
def CV(omega, q):
    key = (omega, q)
    if key not in _cv:
        pi, S = omega
        img = {view(msg((0,) * A, r, pi), S) for r in RS}          # V G (F^P)
        ok = all(view(msg(d, (0,) * P, pi), S) in img for d in DS if dot(q, d) == 0)
        _cv[key] = ok
    return _cv[key]

def claim(D, c, a, MSG):
    q = (c[0], a if MSG else c[1], 1)
    return q, dot(q, D)

def attempt_law_real(D, delta, MSG):
    """law of one attempt's clear view under D_int (all randomness fresh)."""
    law = defaultdict(Fr)
    for U, pU in ((0, Fr(1, 2) - delta), (1, Fr(1, 2) + delta)):
        for c in CS:
            a = D[c[0]] ^ U
            for om in OMEGAS:
                for r in RS:
                    Y = view(msg(D, r, om[0]), om[1])
                    law[(c, a, om, Y)] += pU * Fr(1, len(CS) * len(OMEGAS) * len(RS))
    return law

def attempt_law_sim(MSG):
    """S_int: a uniform, (q,t) by the verifier's code, m' = iota(t e_A) + G r'."""
    law = defaultdict(Fr)
    for a in (0, 1):
        for c in CS:
            q = (c[0], a if MSG else c[1], 1)
            # the simulator does not know D; t is NOT available from (c,a) in this toy unless it is a message.
            # As in Hinoki, t is a public function of the pre transcript: here we make it one by sending it:
            for t in (0, 1):
                pass
    return law

# In Hinoki t is a function of (coins, messages). In the toy we add t as a masked pre-message:
# a2 = t + U2 is NOT what Hinoki does; instead we follow Hinoki literally: the target is computed from the
# masked messages.  Toy version: the target is t = <q, D>; the pre-message a = D[c0] + U determines nothing
# about t, so we let the prover SEND t in the clear and count it as part of the claim (public direction):
# t is the one allowed public functional <q, D>.  To keep the simulation exact, the witness-independent
# law of t is obtained by letting the last data word carry a uniform blind (as the blind b^2 word in Hinoki):
# D_A is uniform and independent, so t = <q, D> is uniform for every (c, a) because q_A = 1.

def attempt_real(Dw, delta, MSG):
    """Dw = (D_0, D_1): witness part; D_2 = blind, uniform.  View: (c, a, t, omega, Y)."""
    law = defaultdict(Fr)
    for b in (0, 1):
        D = (Dw[0], Dw[1], b)
        for U, pU in ((0, Fr(1, 2) - delta), (1, Fr(1, 2) + delta)):
            for c in CS:
                a = D[c[0]] ^ U
                q, t = claim(D, c, a, MSG)
                for om in OMEGAS:
                    for r in RS:
                        Y = view(msg(D, r, om[0]), om[1])
                        law[(c, a, t, om, Y)] += Fr(1, 2) * pU * Fr(1, len(CS) * len(OMEGAS) * len(RS))
    return law

def attempt_sim(MSG):
    law = defaultdict(Fr)
    for c in CS:
        for a in (0, 1):
            for t in (0, 1):
                q = (c[0], a if MSG else c[1], 1)
                for om in OMEGAS:
                    for r in RS:
                        Y = view(msg((0, 0, t), r, om[0]), om[1])      # iota(t e_A) + G r'
                        law[(c, a, t, om, Y)] += Fr(1, len(CS) * 4 * len(OMEGAS) * len(RS))
    return law

def qof(z, MSG):
    c, a, t, om, Y = z
    return (c[0], a if MSG else c[1], 1)

def sd(l1, l2):
    keys = set(l1) | set(l2)
    return sum(abs(l1.get(k, Fr(0)) - l2.get(k, Fr(0))) for k in keys) / 2

def loop_law(att, good, R, release_last=False):
    """exact law of (T, z) of the capped loop with i.i.d. attempts; BOT at the cap."""
    p = sum(w for z, w in att.items() if good(z))
    out = defaultdict(Fr)
    for k in range(1, R + 1):
        for z, w in att.items():
            if good(z):
                out[(k, z)] += (1 - p) ** (k - 1) * w
    if release_last:
        # variant (b): at the cap release the last attempt although it failed
        for z, w in att.items():
            if not good(z):
                out[(R, z)] += (1 - p) ** (R - 1) * w
    else:
        out[('BOT',)] += (1 - p) ** R
    return out, p

def two_attempt_direct(Dw, delta, MSG, good, keepU, keepr):
    """R = 2, enumeration of ALL randomness of both attempts (no use of the i.i.d. lemma): the sum over
    (secrets_1, public_1, secrets_2, public_2) is regrouped by the secrets (b, U, r) of each attempt, exactly.
    keepU / keepr: partial redraw (the inner masks U and blind b, resp. the compact pads r, are kept;
    coins and datum are fresh in the second attempt)."""
    out = defaultdict(Fr)
    pU = {0: Fr(1, 2) - delta, 1: Fr(1, 2) + delta}
    pub = [(c, om) for c in CS for om in OMEGAS]
    wpub = Fr(1, len(pub))
    def att(D, U, c, om, r):
        a = D[c[0]] ^ U
        q, t = claim(D, c, a, MSG)
        return (c, a, t, om, view(msg(D, r, om[0]), om[1]))
    secrets = [(b, U, r) for b in (0, 1) for U in (0, 1) for r in RS]
    wsec = {s: Fr(1, 2) * pU[s[1]] * Fr(1, len(RS)) for s in secrets}
    views = {s: [att((Dw[0], Dw[1], s[0]), s[1], c, om, s[2]) for (c, om) in pub] for s in secrets}
    fail = {}
    for s in secrets:
        f = 0
        for z in views[s]:
            if good(z):
                out[(1, z)] += wsec[s] * wpub
            else:
                f += 1
        fail[s] = wsec[s] * wpub * f            # Pr[secrets_1 = s and attempt 1 fails]
    for s1 in secrets:
        if fail[s1] == 0:
            continue
        for s2 in secrets:
            if keepU and (s2[0], s2[1]) != (s1[0], s1[1]):
                continue
            if keepr and s2[2] != s1[2]:
                continue
            w2 = (Fr(1) if keepU else Fr(1, 2) * pU[s2[1]]) * (Fr(1) if keepr else Fr(1, len(RS)))
            for z in views[s2]:
                if good(z):
                    out[(2, z)] += fail[s1] * w2 * wpub
                else:
                    out[('BOT',)] += fail[s1] * w2 * wpub
    return out

def run(delta, MSG, goodname, log):
    goods = {
        'exact':  lambda z: CV(z[3], qof(z, MSG)),                               # Good = (CV)
        'strict': lambda z: CV(z[3], qof(z, MSG)) and z[3][1] != (0, 1),          # Good strictly inside (CV)
        'loose':  lambda z: CV(z[3], qof(z, MSG)) or z[3][0] == (0, 0, 0),        # Good not inside (CV): residual
        'qfree':  lambda z: all(CV(z[3], (x, y, 1)) for x in (0, 1) for y in (0, 1)),   # depends on omega only
        'none':   lambda z: True,                                                # unchecked prover
    }
    good = goods[goodname]
    simatt = attempt_sim(MSG)
    pS = sum(w for z, w in simatt.items() if good(z))
    # eps_pre: SD of the pre parts (c, a, t)
    def pre(l):
        o = defaultdict(Fr)
        for z, w in l.items():
            o[z[:3]] += w
        return o
    # eps_res = sup_q Pr_omega[Good and not CV] ; Good may depend on q only through q here
    res = Fr(0)
    for q in [(x, y, 1) for x in (0, 1) for y in (0, 1)]:
        cnt = 0
        for om in OMEGAS:
            z = ((q[0], q[1]), q[1], 0, om, None)
            if good(z) and not CV(om, q):
                cnt += 1
        res = max(res, Fr(cnt, len(OMEGAS)))
    eps_cv = max(Fr(sum(1 for om in OMEGAS if not CV(om, (x, y, 1))), len(OMEGAS)) for x in (0, 1) for y in (0, 1))
    worst = {}
    Tlaws = {}
    for Dw in itertools.product((0, 1), repeat=2):
        att = attempt_real(Dw, delta, MSG)
        assert sum(att.values()) == 1 and sum(simatt.values()) == 1
        eps_pre = sd(pre(att), pre(simatt))
        p = sum(w for z, w in att.items() if good(z))
        assert abs(p - pS) <= eps_pre, "acceptance probabilities differ by more than eps_pre"
        sd1 = sd(att, simatt)                                     # unchecked, Theorem RED
        assert sd1 <= eps_pre + eps_cv
        for R in (1, 2, 3, 8):
            lr, _ = loop_law(att, good, R)
            ls, _ = loop_law(simatt, good, R)
            d = sd(lr, ls)
            assert max(p, pS) > 0
            bound = min(Fr(R), 1 / max(p, pS)) * (eps_pre + res)
            assert d <= bound, (Dw, R, d, bound)
            worst[('full', R)] = max(worst.get(('full', R), Fr(0)), d)
            worst[('bound', R)] = max(worst.get(('bound', R), Fr(0)), bound)
            # variant (b): release the last attempt at the cap
            lrb, _ = loop_law(att, good, R, release_last=True)
            lsb, _ = loop_law(simatt, good, R, release_last=True)
            db = sd(lrb, lsb)
            assert db <= bound + (1 - min(p, pS)) ** R + 0, (Dw, R, db)
            worst[('last', R)] = max(worst.get(('last', R), Fr(0)), db)
            # law of T alone
            Tl = defaultdict(Fr)
            for k, w in lr.items():
                Tl[k[0]] += w
            Tlaws[(Dw, R)] = Tl
        # direct two-attempt enumeration: the i.i.d. lemma itself, and the partial redraws
        ls2, _ = loop_law(simatt, good, 2)
        lr2, _ = loop_law(att, good, 2)
        for keepU, keepr in ((False, False), (False, True), (True, False), (True, True)):
            direct = two_attempt_direct(Dw, delta, MSG, good, keepU, keepr)
            assert sum(direct.values()) == 1
            d = sd(direct, ls2)
            name = 'direct keepU=%d keepr=%d' % (keepU, keepr)
            worst[name] = max(worst.get(name, Fr(0)), d)
            if not keepU:
                # Lemma GEO: with fresh inner masks the direct experiment equals the i.i.d. loop law EXACTLY
                assert sd(direct, lr2) == 0, name
            # Proposition PART: coupling bound
            assert d <= min(Fr(2), 1 / max(p, pS)) * (eps_pre + res) + (1 - p), name
        worst['eps_pre'] = max(worst.get('eps_pre', Fr(0)), eps_pre)
        worst['p_real_min'] = min(worst.get('p_real_min', Fr(1)), p)
        worst['unchecked'] = max(worst.get('unchecked', Fr(0)), sd1)
    # witness (in)dependence of T
    for R in (2, 8):
        dT = max(sd(Tlaws[(D1, R)], Tlaws[(D2, R)]) for D1 in itertools.product((0, 1), repeat=2)
                 for D2 in itertools.product((0, 1), repeat=2))
        worst[('T-witness-dependence', R)] = dT
        assert dT <= 2 * min(Fr(R), 1 / pS) * worst['eps_pre'] + 0
    print('--- delta=%s MSG=%d Good=%s : eps_pre=%s eps_CV=%s eps_res=%s p_sim=%s' % (
        delta, MSG, goodname, worst['eps_pre'], eps_cv, res, pS), file=log)
    for k in sorted(worst, key=str):
        v = worst[k]
        print('   %-28s %s  (%.6g)' % (k, v, float(v)), file=log)
    return worst, res

if __name__ == '__main__':
    log = sys.stdout
    summary = []
    for delta in (Fr(0), Fr(1, 64)):
        for MSG in (0, 1):
            for g in ('none', 'exact', 'strict', 'loose', 'qfree'):
                w, res = run(delta, MSG, g, log)
                summary.append((delta, MSG, g, w, res))
    print('\n=== assertions of the script, all passed ===', file=log)
    print('1. unchecked prover: SD <= eps_pre + eps_CV (Theorem RED)', file=log)
    print('2. checked prover, full restart, cap R in {1,2,3,8}: SD((T,z)) <= min(R, 1/max(p,p_S)) (eps_pre + eps_res)', file=log)
    print('3. variant "release the last attempt at the cap": SD <= that + (1 - min(p,p_S))^R', file=log)
    print('4. direct enumeration of two attempts with fresh inner masks == i.i.d. loop law (Lemma GEO), also with the pads r kept', file=log)
    print('5. partial redraw keeping U: SD <= bound + (1 - p) (Proposition PART)', file=log)
    print('6. |p_W - p_S| <= eps_pre; SD(T_W, T_W\') <= 2 min(R,1/p_S) eps_pre', file=log)
    # headline facts
    for delta, MSG, g, w, res in summary:
        if delta == 0 and g in ('exact', 'strict', 'qfree'):
            assert w[('full', 8)] == 0, "exact check, eps_pre = 0: must be perfect"
            assert w['direct keepU=0 keepr=1'] == 0
        if delta == 0 and g == 'qfree':
            assert w['direct keepU=1 keepr=1'] == 0, "omega-only Good: partial redraw exact"
    print('7. eps_pre = 0 and Good inside (CV): SD = 0 exactly (full restart; also with r kept)', file=log)
    print('8. eps_pre = 0 and Good a function of omega only: SD = 0 exactly even when U and r are kept', file=log)
    leak = [(MSG, g, w['direct keepU=1 keepr=0']) for delta, MSG, g, w, res in summary if delta == 0 and g in ('exact', 'strict')]
    print('9. eps_pre = 0, Good inside (CV), inner masks U KEPT across the retry (SD of the released (T, view) to the simulator):', file=log)
    for MSG, g, v in leak:
        print('      q %s, Good=%s: SD = %s' % ('depends on a prover message' if MSG else 'is a function of coins', g, v), file=log)
