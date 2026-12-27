// hyb-inherit: own structural model of the BEEP opening view for the Recovery stand-in
// Policy::new(15,[6,8],18,3,30100,Some([14,10])), written from src/pcs/beep/mod.rs (prove_or_verify),
// compact_mask.rs (Layout::visit / mask / extend_weights) and commitment.rs (rows, NovelBasis).
// Step 1 validates every row against a REAL proof (dump made by rsdump from the crate's own prover).
#include "gf.h"
#include <omp.h>
#define N 32768
#define NPAD 2048
#define MIX0 2560
#define START 2668
#define NDATA 30100
#define UC 32256
typedef struct { F pins[2], g0[3]; F pts[7][6]; int np[7]; F x[7]; F gam[7][7]; F pin1[2]; F gsw[40]; int q0[37], q1[28]; } Chal;
typedef struct { int lvl, len, chosen, kind, fold, idx; F *u; F rho; } Src;   // kind 0 header,1 deep,2 pin1,3 query
static int pad_of[N]; static F scale_[N]; static F *msg, *qv; static F target;
static F *vals; static int nvals;
static const int NP[7] = {6, 6, 5, 5, 5, 5, 5};

typedef struct {
    F **nc; int nnc; F *coef[14]; int ord[1200]; int nord;
    Src src[90]; int nsrc; F eq[8][128];
} Model;

static void eq_tables(Model *M, const Chal *c) {
    for (int f = 0; f <= 7; f++) {
        F *w = M->eq[f]; w[0] = FONE; int len = 1;
        for (int g = 0; g < f; g++) { for (int i = 0; i < len; i++) { F hi = fmul(w[i], c->x[g]); w[i] = fadd(w[i], hi); w[len + i] = hi; } len <<= 1; }
    }
}
static void pullback(const Model *M, int f, const F *W, F *row) {
    int mask = (1 << f) - 1;
    for (int j = 0; j < N; j++) row[j] = fmul(W[j >> f], M->eq[f][j & mask]);
}
static void interleaved(int log, int lanes_log, F z, F *out) { // X_i(z^lanes) z^j at index lanes*i+j
    int lanes = 1 << lanes_log; F lp = z; for (int i = 0; i < lanes_log; i++) lp = fsq(lp);
    F *outer = falloc(1 << (log - lanes_log)); nb_at(log - lanes_log, lp, outer);
    F pw[16]; pw[0] = FONE; for (int j = 1; j < lanes; j++) pw[j] = fmul(pw[j - 1], z);
    for (int i = 0; i < (1 << (log - lanes_log)); i++) for (int j = 0; j < lanes; j++) out[lanes * i + j] = fmul(outer[i], pw[j]);
    free(outer);
}
static void bind_low(F *w, int len, F x) { for (int i = 0; i < len / 2; i++) w[i] = fadd(w[2 * i], fmul(x, fadd(w[2 * i + 1], w[2 * i]))); }
static F *newrow_nc(Model *M) { F *r = falloc(N); M->nc[M->nnc] = r; M->ord[M->nord++] = M->nnc; M->nnc++; return r; }
static void add_src(Model *M, int lvl, int len, const F *u, F rho, int chosen, int kind, int fold, int idx) {
    Src *s = &M->src[M->nsrc++]; s->lvl = lvl; s->len = len; s->u = falloc(len); memcpy(s->u, u, len * sizeof(F)); s->rho = rho; s->chosen = chosen; s->kind = kind; s->fold = fold; s->idx = idx;
}
// emit: 1 = build nc rows and sources too; 0 = coefficient rows only
static void build(Model *M, const Chal *c, int emit) {
    eq_tables(M, c);
    if (emit) { M->nnc = 0; M->nord = 0; M->nsrc = 0; }
    F *w = falloc(N), *tmp = falloc(N), *W = falloc(N);
    // ext_s(q): extend_weights
    for (int i = 0; i < NDATA; i++) w[START + i] = qv[i];
    for (int pos = START; pos < N; pos++) w[pad_of[pos]] = fadd(w[pad_of[pos]], fmul(scale_[pos], qv[pos - START]));
    for (int j = 0; j < N; j++) w[j] = fmul(w[j], c->g0[0]);
    for (int i = 0; i < 2; i++) {
        interleaved(15, 4, c->pins[i], tmp);
        if (emit) { memcpy(newrow_nc(M), tmp, N * sizeof(F)); add_src(M, 0, N, tmp, c->pins[i], 1, 0, -1, i); }
        for (int j = 0; j < N; j++) w[j] = fadd(w[j], fmul(c->g0[1 + i], tmp[j]));
    }
    int log = 15;
    for (int f = 0; f < 7; f++) {
        log--; int len = 1 << (log + 1), half = 1 << log, np = NP[f];
        F *dw[6];
        for (int i = 0; i < np; i++) {
            dw[i] = falloc(half);
            if (f == 0) interleaved(log, 3, c->pts[f][i], dw[i]); else nb_at(log, c->pts[f][i], dw[i]);
            if (emit) for (int b = 0; b < 2; b++) {
                memset(W, 0, len * sizeof(F)); for (int k = 0; k < half; k++) W[2 * k + b] = dw[i][k];
                pullback(M, f, W, newrow_nc(M));
            }
        }
        // coefficient rows from the current weights
        for (int k = 0; k < half; k++) { W[2 * k] = w[2 * k]; W[2 * k + 1] = FZERO; }
        pullback(M, f, W, M->coef[2 * f]); if (emit) M->ord[M->nord++] = 10000 + 2 * f;
        for (int k = 0; k < half; k++) { W[2 * k] = fadd(w[2 * k], w[2 * k + 1]); W[2 * k + 1] = W[2 * k]; }
        pullback(M, f, W, M->coef[2 * f + 1]); if (emit) M->ord[M->nord++] = 10000 + 2 * f + 1;
        bind_low(w, len, c->x[f]);
        for (int k = 0; k < half; k++) { F s = fmul(c->gam[f][0], w[k]); for (int i = 0; i < np; i++) s = fadd(s, fmul(c->gam[f][1 + i], dw[i][k])); w[k] = s; }
        if (emit) for (int i = 0; i < np; i++) add_src(M, f + 1, half, dw[i], c->pts[f][i], (f <= 3 && i < 2) || (f == 4 && i < 3), 1, f, i);
        for (int i = 0; i < np; i++) free(dw[i]);
        if (f == 3) { // level switch
            F *pin[2];
            for (int i = 0; i < 2; i++) { pin[i] = falloc(2048); nb_at(11, c->pin1[i], pin[i]); if (emit) { pullback(M, 4, pin[i], newrow_nc(M)); add_src(M, 4, 2048, pin[i], c->pin1[i], 0, 2, -1, i); } }
            for (int k = 0; k < 2048; k++) w[k] = fadd(fmul(c->gsw[0], w[k]), fadd(fmul(c->gsw[1], pin[0][k]), fmul(c->gsw[2], pin[1][k])));
            for (int i = 0; i < 37; i++) {
                nb_at(11, f_bits((uint64_t)c->q0[i]), tmp);
                if (emit) { for (int l = 0; l < 16; l++) { F *r = newrow_nc(M); for (int a = 0; a < 2048; a++) r[16 * a + l] = tmp[a]; } add_src(M, 4, 2048, tmp, f_bits((uint64_t)c->q0[i]), 0, 3, -1, i); }
                for (int k = 0; k < 2048; k++) w[k] = fadd(w[k], fmul(c->gsw[3 + i], tmp[k]));
            }
            free(pin[0]); free(pin[1]);
        }
    }
    if (emit) {
        for (int k = 0; k < 256; k++) { F *r = newrow_nc(M); for (int j = 0; j < 128; j++) r[128 * k + j] = M->eq[7][j]; }
        for (int i = 0; i < 28; i++) {
            nb_at(8, f_bits((uint64_t)c->q1[i]), tmp);
            for (int lp = 0; lp < 8; lp++) { memset(W, 0, 2048 * sizeof(F)); for (int k = 0; k < 256; k++) W[8 * k + lp] = tmp[k]; pullback(M, 4, W, newrow_nc(M)); }
        }
    }
    free(w); free(tmp); free(W);
}
static void lanes_x(int x, F **rows) { F *t = falloc(2048); nb_at(11, f_bits((uint64_t)x), t); for (int l = 0; l < 16; l++) { memset(rows[l], 0, N * sizeof(F)); for (int a = 0; a < 2048; a++) rows[l][16 * a + l] = t[a]; } free(t); }
// functionals built from a source: which = 0: O = <odd m, even u>; 1: E = <even m, even u>; 2: kappa = <even+odd m, even+odd u>
static void src_row(const Model *M, const Src *s, int which, F *row) {
    F *W = falloc(s->len);
    for (int i = 0; i < s->len / 2; i++) {
        if (which == 0) W[2 * i + 1] = s->u[2 * i];
        else if (which == 1) W[2 * i] = s->u[2 * i];
        else { W[2 * i] = fadd(s->u[2 * i], s->u[2 * i + 1]); W[2 * i + 1] = W[2 * i]; }
    }
    pullback(M, s->lvl, W, row); free(W);
}
static void gatherU(const F *row, F *out) { memcpy(out, row, NPAD * sizeof(F)); memcpy(out + NPAD, row + MIX0, (N - MIX0) * sizeof(F)); }
static void compG(const F *row, F *out) { memcpy(out, row, NPAD * sizeof(F)); for (int pos = MIX0; pos < N; pos++) out[pad_of[pos]] = fadd(out[pad_of[pos]], fmul(scale_[pos], row[pos])); }
static F dotN(const F *a, const F *b) { F s = FZERO; for (int j = 0; j < N; j++) s = fadd(s, fmul(a[j], b[j])); return s; }
static F rdF(FILE *f) { uint64_t a[2]; if (fread(a, 8, 2, f) != 2) exit(2); return f_set(a[1], a[0]); }
static uint64_t rdU(FILE *f) { uint64_t a; if (fread(&a, 8, 1, f) != 1) exit(2); return a; }
static void load(const char *path, Chal *c) {
    FILE *f = fopen(path, "rb"); if (!f) { perror(path); exit(1); }
    uint64_t words = rdU(f), dw = rdU(f), pads = rdU(f), ml = rdU(f);
    if (words != N || dw != NDATA || pads != NPAD || ml != N - MIX0) { fprintf(stderr, "layout mismatch %lu %lu %lu %lu\n", words, dw, pads, ml); exit(1); }
    for (int j = 0; j < N; j++) pad_of[j] = -1;
    for (uint64_t i = 0; i < ml; i++) { uint64_t pos = rdU(f), pad = rdU(f); F s = rdF(f); if (pos < MIX0 || pad >= NPAD || pad % 128 == pos % 128 || fis0(s)) { fprintf(stderr, "mixer rule\n"); exit(1); } pad_of[pos] = (int)pad; scale_[pos] = s; }
    msg = falloc(N); for (int j = 0; j < N; j++) msg[j] = rdF(f);
    qv = falloc(NDATA); for (int j = 0; j < NDATA; j++) qv[j] = rdF(f);
    target = rdF(f);
    uint64_t nch = rdU(f); if (nch != 135) { fprintf(stderr, "challenge count %lu\n", nch); exit(1); }
    c->pins[0] = rdF(f); c->pins[1] = rdF(f); for (int i = 0; i < 3; i++) c->g0[i] = rdF(f);
    for (int fo = 0; fo < 7; fo++) {
        c->np[fo] = NP[fo];
        for (int i = 0; i < NP[fo]; i++) c->pts[fo][i] = rdF(f);
        c->x[fo] = rdF(f);
        for (int i = 0; i <= NP[fo]; i++) c->gam[fo][i] = rdF(f);
        if (fo == 3) { c->pin1[0] = rdF(f); c->pin1[1] = rdF(f); for (int i = 0; i < 40; i++) c->gsw[i] = rdF(f); }
    }
    if (rdU(f) != 37) exit(3); for (int i = 0; i < 37; i++) c->q0[i] = (int)rdU(f);
    if (rdU(f) != 28) exit(3); for (int i = 0; i < 28; i++) c->q1[i] = (int)rdU(f);
    nvals = (int)rdU(f); vals = falloc(nvals); for (int i = 0; i < nvals; i++) vals[i] = rdF(f);
    fclose(f);
}
static int cmpint(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
static F pow2k(F a, int k) { for (int i = 0; i < k; i++) a = fsq(a); return a; }

// ---- bipartite matching (Kuhn) ----
#define LMAX 1000
static int *adj[LMAX], *adjc[LMAX], nadj[LMAX], matchR[1056], matchRc[1056], matchL[LMAX], matchLc[LMAX], seen[1056];
static int try_aug(int u) {
    for (int e = 0; e < nadj[u]; e++) { int v = adj[u][e]; if (seen[v]) continue; seen[v] = 1;
        if (matchR[v] < 0 || try_aug(matchR[v])) { matchR[v] = u; matchRc[v] = adjc[u][e]; matchL[u] = v; matchLc[u] = adjc[u][e]; return 1; } }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: model dump.bin [opts]\n"); return 1; }
    nb_init(); setvbuf(stdout, NULL, _IOLBF, 0);
    Chal *c = calloc(1, sizeof(Chal)); load(argv[1], c);
    int do_ranks = 0, synth = 0, cluster = 0, coll = 0, nx = 0, xs[16], zerod = 0, qzero = 0, g0zero = 0, deadw = 0;
    uint64_t seed = 1;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "-ranks")) do_ranks = 1;
        else if (!strcmp(argv[i], "-synth")) { synth = 1; seed = strtoull(argv[++i], 0, 10); }
        else if (!strcmp(argv[i], "-cluster")) cluster = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-coll")) coll = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-x")) xs[nx++] = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-zerod")) zerod = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-qzero")) qzero = 1;
        else if (!strcmp(argv[i], "-g0zero")) g0zero = 1;
        else if (!strcmp(argv[i], "-dead")) deadw = atoi(argv[++i]);
    }
    Model *M = calloc(1, sizeof(Model)); M->nc = calloc(1200, sizeof(F *)); for (int i = 0; i < 14; i++) M->coef[i] = falloc(N);
    // ---------- step 1: the real transcript ----------
    build(M, c, 1);
    int bad = 0;
    if (M->nord != nvals) { printf("ORDER MISMATCH %d %d\n", M->nord, nvals); return 1; }
    #pragma omp parallel for reduction(+:bad)
    for (int i = 0; i < nvals; i++) { const F *r = M->ord[i] >= 10000 ? M->coef[M->ord[i] - 10000] : M->nc[M->ord[i]]; if (!feq(dotN(r, msg), vals[i])) bad++; }
    // message layout checks
    int zr = 0; for (int j = NPAD; j < MIX0; j++) if (!fis0(msg[j])) zr++;
    printf("VALIDATE against the real proof: %d functionals (nc %d + coef 14), mismatches %d; zero-region nonzero words %d\n", nvals, M->nnc, bad, zr);
    // mixer law checks: per final lane distinct pads, pad%128 != lane
    { int ok = 1; for (int lane = 0; lane < 128; lane++) { char used[NPAD]; memset(used, 0, NPAD); for (int pos = MIX0 + lane; pos < N; pos += 128) { int p = pad_of[pos]; if (p < 0 || p % 128 == lane || used[p]) ok = 0; used[p] = 1; } } printf("mixer: every mixed position in [%d,%d) has a pad, distinct within each final lane, pad%%128 != lane: %s\n", MIX0, N, ok ? "yes" : "NO"); }
    // ext_s(q) is pad-free and <ext,m> = target
    { F *e = falloc(N), *g = falloc(NPAD); for (int i = 0; i < NDATA; i++) e[START + i] = qv[i]; for (int pos = START; pos < N; pos++) e[pad_of[pos]] = fadd(e[pad_of[pos]], fmul(scale_[pos], qv[pos - START]));
      compG(e, g); int nz = 0; for (int j = 0; j < NPAD; j++) if (!fis0(g[j])) nz++; printf("ext_s(q): <ext,m>==target %s; ext∘G nonzero entries %d\n", feq(dotN(e, msg), target) ? "yes" : "NO", nz); free(e); free(g); }
    if (bad) return 1;
    { // ---------- tensor tables (k0.md 4.3, t100-lvl0 section 1), checked entrywise on all N coordinates of the real transcript ----------
        int tf = 0, tn = 0; F *sl = falloc(8192), *t13 = falloc(8192); F lane[16], lanep[8];
        F *e0 = M->eq[4];
        #define CHK0(rowp) { for (int a_ = 0; a_ < 2048; a_++) for (int l_ = 0; l_ < 16; l_++) if (!feq((rowp)[16 * a_ + l_], fmul(lane[l_], sl[a_]))) { tf++; a_ = 2048; break; } tn++; }
        #define CHK1(rowp) { for (int k_ = 0; k_ < 256; k_++) for (int q_ = 0; q_ < 128; q_++) if (!feq((rowp)[128 * k_ + q_], fmul(fmul(e0[q_ & 15], lanep[q_ >> 4]), sl[k_]))) { tf++; k_ = 256; break; } tn++; }
        F *orow = falloc(N); int nci = 0;
        for (int i = 0; i < 2; i++) { F z = c->pins[i]; nb_at(11, pow2k(z, 4), sl); lane[0] = FONE; for (int l = 1; l < 16; l++) lane[l] = fmul(lane[l - 1], z); CHK0(M->nc[nci]); nci++;
            // O_s header: (0,1)x(1,z^2)x(1,z^4)x(1,z^8)
            for (int l = 0; l < 16; l++) lane[l] = (l & 1) ? pow2k(z, 0), fmul(FONE, ({F p_ = FONE; for (int q_ = 0; q_ < l - 1; q_++) p_ = fmul(p_, z); p_; })) : FZERO;
            src_row(M, &M->src[i], 0, orow); CHK0(orow); }
        int si = 2;
        for (int f = 0; f < 4; f++) for (int i = 0; i < NP[f]; i++) { F z = c->pts[f][i];
            F X1 = z, X2 = fmul(fmul(z, fadd(z, FONE)), nb_inv[1]);
            if (f == 0) nb_at(11, pow2k(z, 3), sl); else { nb_at(13, z, t13); for (int a = 0; a < 2048; a++) sl[a] = t13[(8 >> f) * a]; }
            for (int b = 0; b < 2; b++) {
                for (int l = 0; l < 16; l++) {
                    if (f == 0) { F p_ = FONE; for (int q_ = 0; q_ < (l >> 1); q_++) p_ = fmul(p_, z); lane[l] = ((l & 1) == b) ? p_ : FZERO; }
                    else { int hi = l >> (f + 1); F xh = hi == 0 ? FONE : hi == 1 ? X1 : hi == 2 ? X2 : fmul(X1, X2); lane[l] = (((l >> f) & 1) == b) ? fmul(M->eq[f][l & ((1 << f) - 1)], xh) : FZERO; }
                }
                CHK0(M->nc[nci]); nci++;
            }
            // O_s of the source of this point (level f+1): lane tables for levels 1,2,3
            Src *S = &M->src[si++]; if (S->lvl != f + 1 || !feq(S->rho, z)) { printf("source order\n"); return 1; }
            if (f <= 2) { src_row(M, S, 0, orow);
                for (int l = 0; l < 16; l++) {
                    if (f == 0) { int h2 = l >> 1; F p_ = FONE; for (int q_ = 0; q_ < h2 - 1; q_++) p_ = fmul(p_, z); lane[l] = (h2 & 1) ? fmul(M->eq[1][l & 1], p_) : FZERO; }       // eps0 x (0,1) x (1,z^2) x (1,z^4)
                    if (f == 1) { int h4 = l >> 2; lane[l] = (h4 & 1) ? fmul(M->eq[2][l & 3], (h4 == 3) ? X2 : FONE) : FZERO; }                                                      // eps0 x eps1 x (0,1) x (1,X2)
                    if (f == 2) { lane[l] = (l >> 3) ? M->eq[3][l & 7] : FZERO; }                                                                                                    // eps0 x eps1 x eps2 x (0,1)
                }
                CHK0(orow); }
            if (f == 3) { // level-4 source: O_s = e0 x ([l' odd] X_{l'-1}(z)) x X_{8k}(z)
                src_row(M, S, 0, orow); nb_at(11, z, t13); for (int k = 0; k < 256; k++) sl[k] = t13[8 * k]; for (int lp = 0; lp < 8; lp++) lanep[lp] = (lp & 1) ? t13[lp - 1] : FZERO; CHK1(orow); }
        }
        // level-1 pins, then 592 opened lanes
        for (int i = 0; i < 2; i++) { nb_at(11, c->pin1[i], t13); for (int k = 0; k < 256; k++) sl[k] = t13[8 * k]; for (int lp = 0; lp < 8; lp++) lanep[lp] = t13[lp]; CHK1(M->nc[nci]); nci++; }
        for (int i = 0; i < 37; i++) { nb_at(11, f_bits((uint64_t)c->q0[i]), sl); for (int l0 = 0; l0 < 16; l0++) { for (int l = 0; l < 16; l++) lane[l] = l == l0 ? FONE : FZERO; CHK0(M->nc[nci]); nci++; } }
        si += 2 + 37;
        for (int f = 4; f < 7; f++) for (int i = 0; i < 5; i++) { F z = c->pts[f][i]; nb_at(10, z, t13); F X1 = z, X2 = fmul(fmul(z, fadd(z, FONE)), nb_inv[1]);
            for (int k = 0; k < 256; k++) sl[k] = t13[(1 << (6 - f)) * k];
            for (int b = 0; b < 2; b++) { for (int lp = 0; lp < 8; lp++) { int g_ = f - 4; int hi = lp >> (g_ + 1); F xh = hi == 0 ? FONE : hi == 1 ? X1 : hi == 2 ? X2 : fmul(X1, X2);
                    F eqv = g_ == 0 ? FONE : g_ == 1 ? ((lp & 1) ? c->x[4] : fadd(FONE, c->x[4])) : fmul((lp & 1) ? c->x[4] : fadd(FONE, c->x[4]), (lp & 2) ? c->x[5] : fadd(FONE, c->x[5]));
                    lanep[lp] = (((lp >> g_) & 1) == b) ? fmul(eqv, xh) : FZERO; }
                CHK1(M->nc[nci]); nci++; }
            Src *S = &M->src[si++]; if (S->lvl != f + 1 || !feq(S->rho, z)) { printf("source order 2\n"); return 1; }
            if (f == 4) { src_row(M, S, 0, orow); for (int k = 0; k < 256; k++) sl[k] = t13[4 * k];
                for (int lp = 0; lp < 8; lp++) { int h2 = lp >> 1; lanep[lp] = (h2 & 1) ? fmul((lp & 1) ? c->x[4] : fadd(FONE, c->x[4]), h2 == 3 ? X2 : FONE) : FZERO; }   // eps4 x (0,1) x (1,X2)
                CHK1(orow); }
        }
        for (int k0 = 0; k0 < 256; k0++) { for (int k = 0; k < 256; k++) sl[k] = k == k0 ? FONE : FZERO; for (int lp = 0; lp < 8; lp++) lanep[lp] = M->eq[7][16 * lp] ; 
            /* eq[7][16 l' + l] = e0[l] e1[l'] and e0[0] != 1 in general: divide */ F i0 = finv(e0[0]); for (int lp = 0; lp < 8; lp++) lanep[lp] = fmul(lanep[lp], i0); CHK1(M->nc[nci]); nci++; }
        for (int i = 0; i < 28; i++) { nb_at(8, f_bits((uint64_t)c->q1[i]), sl); for (int l0 = 0; l0 < 8; l0++) { for (int lp = 0; lp < 8; lp++) lanep[lp] = lp == l0 ? FONE : FZERO; CHK1(M->nc[nci]); nci++; } }
        printf("TENSOR TABLES: %d rows (all %d nc rows and the 13 O_s of S* plus non-chosen O_s of levels 1..5) compared entrywise with (lane vector) x (slice): %d mismatches\n", tn, nci, tf);
        // (D2), (D3) at the transcript's values
        { F x5 = c->x[5], x6 = c->x[6]; F Mx[3][3];
          for (int s = 0; s < 3; s++) { F z = c->pts[4][s]; F B = fsq(fadd(FONE, z)); F A = fadd(z, fmul(fmul(x5, fadd(FONE, x5)), B)); F r6 = fmul(fmul(z, fadd(z, FONE)), nb_inv[1]); F D = fadd(x6, fmul(fadd(FONE, x6), r6));
              Mx[0][s] = fmul(A, D); Mx[1][s] = fmul(B, D); Mx[2][s] = fmul(fadd(FONE, r6), A); }
          F det = FZERO; for (int p0 = 0; p0 < 3; p0++) { int p1 = (p0 + 1) % 3, p2 = (p0 + 2) % 3; det = fadd(det, fmul(Mx[0][p0], fadd(fmul(Mx[1][p1], Mx[2][p2]), fmul(Mx[1][p2], Mx[2][p1])))); }
          printf("(D3) 3x3 determinant at the transcript's fold-4 points: %s\n", fis0(det) ? "ZERO" : "nonzero"); }
    }
    if (!do_ranks) return 0;
    // ---------- step 2: optional synthetic challenge data ----------
    rng_state = 0x1234567ULL * (seed + 77);
    if (synth) {
        c->pins[0] = frand(); c->pins[1] = frand(); for (int i = 0; i < 3; i++) c->g0[i] = frand();
        for (int fo = 0; fo < 7; fo++) { for (int i = 0; i < NP[fo]; i++) c->pts[fo][i] = frand(); c->x[fo] = frand(); for (int i = 0; i <= NP[fo]; i++) c->gam[fo][i] = frand(); }
        c->pin1[0] = frand(); c->pin1[1] = frand(); for (int i = 0; i < 40; i++) c->gsw[i] = frand();
        for (int i = 0; i < 37; i++) { int ok; do { c->q0[i] = (int)(rng64() & 131071); ok = 1; for (int j = 0; j < i; j++) if (c->q0[j] == c->q0[i]) ok = 0; } while (!ok); }
        for (int i = 0; i < 28; i++) { int ok; do { c->q1[i] = (int)(rng64() & 65535); ok = 1; for (int j = 0; j < i; j++) if (c->q1[j] == c->q1[i]) ok = 0; } while (!ok); }
        qsort(c->q0, 37, sizeof(int), cmpint); qsort(c->q1, 28, sizeof(int), cmpint);
        // synthetic scales too (pi kept from the real mixer)
        for (int pos = MIX0; pos < N; pos++) { F s; do s = frand(); while (fis0(s)); scale_[pos] = s; }
        for (int i = 0; i < NDATA; i++) qv[i] = frand();
    }
    if (cluster == 1) { for (int i = 0; i < 37; i++) c->q0[i] = i; for (int i = 0; i < 28; i++) c->q1[i] = i; }
    if (cluster == 2) { for (int i = 0; i < 37; i++) c->q0[i] = 8 * i; for (int i = 0; i < 28; i++) c->q1[i] = 65536 - 28 + i; }
    if (cluster == 3) { for (int i = 0; i < 37; i++) c->q0[i] = 131072 - 37 + i; for (int i = 0; i < 28; i++) c->q1[i] = 256 * i; }
    if (nx == 0) { xs[nx++] = 70001; }
    int x0 = xs[0]; F ax = f_bits((uint64_t)x0);
    if (coll == 1) c->pts[3][0] = ax;                 // fold-3 DEEP point = alpha_x
    if (coll == 2) c->pins[0] = pow2k(ax, 124);       // header point with z^16 = alpha_x
    if (coll == 3) c->pts[0][0] = pow2k(ax, 125);     // fold-0 point with z^8 = alpha_x
    if (coll == 4) c->pts[3][4] = ax;                 // a non-chosen fold-3 point
    if (coll == 5) { c->pts[3][0] = ax; c->pins[0] = pow2k(ax, 124); c->pts[0][0] = pow2k(ax, 125); }
    if (qzero) for (int i = 0; i < NDATA; i++) qv[i] = FZERO;
    if (g0zero) c->g0[0] = FZERO;
    if (zerod & 1) { c->g0[1] = FZERO; c->g0[2] = FZERO; }
    if (zerod & 2) { c->gam[0][1] = FZERO; c->gam[0][2] = FZERO; c->gam[1][1] = FZERO; c->gam[1][2] = FZERO; }
    if (zerod & 4) { c->gam[2][1] = FZERO; c->gam[2][2] = FZERO; c->gam[3][1] = FZERO; c->gam[3][2] = FZERO; }
    if (zerod & 8) { c->gam[4][1] = FZERO; c->gam[4][2] = FZERO; c->gam[4][3] = FZERO; }
    if (deadw) { // adversarial pi: make the first `deadw` mixed words of block 20.. dead (all 16 pads in the reserve), keeping the lane rule
        for (int wd = 0; wd < deadw; wd++) { int base = MIX0 + 16 * wd; for (int l = 0; l < 16; l++) { int pos = base + l, lane = pos % 128; int used[NPAD]; memset(used, 0, sizeof used); for (int p2 = MIX0 + lane; p2 < N; p2 += 128) if (p2 != pos) used[pad_of[p2]] = 1; int p = 0; while (p >= 992 || used[p] || p % 128 == lane) p = (int)(rng64() % 992); pad_of[pos] = p; } }
    }
    if (synth || cluster || coll || qzero || g0zero || zerod || deadw) { for (int i = 0; i < M->nnc; i++) free(M->nc[i]); for (int i = 0; i < M->nsrc; i++) free(M->src[i].u); build(M, c, 1); }
    printf("CONFIG synth=%d seed=%lu cluster=%d coll=%d qzero=%d g0zero=%d zerod=%d dead=%d x0=%d\n", synth, seed, cluster, coll, qzero, g0zero, zerod, deadw, x0);
    double t0 = omp_get_wtime();
    // ---------- step 3: ranks on F^U ----------
    Ech *EU = ech_new(UC, 1300); F *buf = falloc(UC), *row = falloc(N), *row2 = falloc(N);
    // sparse rows first (final words: rows 670..925 in trace order; opened level-0 lanes: 48..639), then the rest
    for (int i = 0; i < M->nnc; i++) if (i >= 670 && i < 926) { gatherU(M->nc[i], buf); ech_add(EU, buf); }
    for (int i = 0; i < M->nnc; i++) if (i >= 48 && i < 640) { gatherU(M->nc[i], buf); ech_add(EU, buf); }
    for (int i = 0; i < M->nnc; i++) if (!(i >= 670 && i < 926) && !(i >= 48 && i < 640)) { gatherU(M->nc[i], buf); ech_add(EU, buf); }
    int rU_nc = EU->n; printf("rank_U(nc) = %d   (%.0fs)\n", rU_nc, omp_get_wtime() - t0);
    // identities (I0),(I2),(I3) for every source of level <= 5: E + rho O in nc, kappa + B O in nc
    int idfail = 0, idn = 0;
    for (int s = 0; s < M->nsrc; s++) { Src *S = &M->src[s]; if (S->lvl > 5) continue;
        F B = fsq(fadd(FONE, S->rho));
        src_row(M, S, 0, row); src_row(M, S, 1, row2); for (int j = 0; j < N; j++) row2[j] = fadd(row2[j], fmul(S->rho, row[j])); gatherU(row2, buf); idfail += ech_reduce(EU, buf); idn++;
        src_row(M, S, 2, row2); for (int j = 0; j < N; j++) row2[j] = fadd(row2[j], fmul(B, row[j])); gatherU(row2, buf); idfail += ech_reduce(EU, buf); idn++; }
    printf("identities E+rho*O in span_U(nc), kappa+(1+rho)^2*O in span_U(nc), all sources of level<=5: %d tested, %d failures\n", idn, idfail);
    // finite differences in the 13 chosen scalars: triangular structure of section 4 of t100-lvl0
    {
        Model *M2 = calloc(1, sizeof(Model)); for (int i = 0; i < 14; i++) M2->coef[i] = falloc(N);
        int fdfail = 0, fdn = 0, lowfail = 0;
        for (int s = 0; s < M->nsrc; s++) { Src *S = &M->src[s]; if (!S->chosen) continue;
            Chal c2 = *c; F *dptr = S->kind == 0 ? &c2.g0[1 + S->idx] : &c2.gam[S->fold][1 + S->idx]; *dptr = fadd(*dptr, FONE);
            build(M2, &c2, 0);
            int f = S->lvl; F cc = (f == 4) ? c->gsw[0] : FONE; F z = S->rho, B = fsq(fadd(FONE, z));
            for (int k = 0; k < 2 * f; k++) { for (int j = 0; j < N; j++) if (!feq(M2->coef[k][j], M->coef[k][j])) { lowfail++; break; } }
            src_row(M, S, 0, row);
            for (int j = 0; j < N; j++) row2[j] = fadd(fadd(M2->coef[2 * f][j], M->coef[2 * f][j]), fmul(fmul(cc, z), row[j])); gatherU(row2, buf); fdfail += ech_reduce(EU, buf); fdn++;
            for (int j = 0; j < N; j++) row2[j] = fadd(fadd(M2->coef[2 * f + 1][j], M->coef[2 * f + 1][j]), fmul(fmul(cc, B), row[j])); gatherU(row2, buf); fdfail += ech_reduce(EU, buf); fdn++;
            if (f == 5) { F x5 = c->x[5], x6 = c->x[6]; F A = fadd(z, fmul(fmul(x5, fadd(FONE, x5)), B)); F r6 = fmul(fmul(z, fadd(z, FONE)), nb_inv[1]); /* X_2(z) */
                F D = fadd(x6, fmul(fadd(FONE, x6), r6)); F co = fmul(fmul(c->gam[5][0], fmul(fadd(FONE, r6), A)), finv(D));
                for (int j = 0; j < N; j++) row2[j] = fadd(fadd(M2->coef[13][j], M->coef[13][j]), fmul(co, row[j])); gatherU(row2, buf); fdfail += ech_reduce(EU, buf); fdn++; }
        }
        printf("finite differences in the 13 chosen scalars: d(c0_f,c1_f)/dd_s = c*(z_s,B_s)*O_s mod nc (and c1_6 for level 5): %d tested, %d failures; lower-fold rows changed: %d\n", fdn, fdfail, lowfail);
    }
    // O_s chosen: gain modulo nc on U
    int gO = 0; for (int s = 0; s < M->nsrc; s++) if (M->src[s].chosen) { src_row(M, &M->src[s], 0, row); gatherU(row, buf); gO += ech_add(EU, buf); }
    int rU_T = EU->n; printf("rank_U(nc+O) - rank_U(nc) = %d (Lemma 5.1 says 13 under (A),(B7),(C))\n", gO);
    F *ln[16]; for (int l = 0; l < 16; l++) ln[l] = falloc(N);
    int gU[16]; for (int k = 0; k < nx; k++) { lanes_x(xs[k], ln); int g = 0; for (int l = 0; l < 16; l++) { gatherU(ln[l], buf); g += ech_add(EU, buf); } gU[k] = g; ech_trunc(EU, rU_T); printf("x=%d: rank_U(nc+O+lanes) - rank_U(nc+O) = %d\n", xs[k], g); }
    ech_free(EU);
    // ---------- step 4: pad ranks at the actual scales and gamma_0 ----------
    F *g = falloc(NPAD);
    Ech *EG = ech_new(NPAD, 1300);
    for (int i = 0; i < M->nnc; i++) { compG(M->nc[i], g); ech_add(EG, g); }
    int r_ncG = EG->n; int gc = 0; for (int i = 0; i < 14; i++) { compG(M->coef[i], g); gc += ech_add(EG, g); }
    int a = EG->n; printf("rank(nc G) = %d, rank(V G) = a = %d = rank(ncG) + %d; a - rank_U(nc) = %d (upper bound says <= 13)\n", r_ncG, a, gc, a - rU_nc);
    int dx[16]; for (int k = 0; k < nx; k++) { lanes_x(xs[k], ln); int gg = 0; for (int l = 0; l < 16; l++) { compG(ln[l], g); gg += ech_add(EG, g); } dx[k] = gg; ech_trunc(EG, a); }
    ech_free(EG);
    // ---------- step 5: D1, K1, matching, Sigma*, Sigma ----------
    // D1(T): 106 block-slice vectors (table re-derived in the notes)
    F *d1[110]; int nd1 = 0; F *t11 = falloc(4096), *t8 = falloc(4096);
    #define ADD_D1(expr) { d1[nd1] = falloc(256); for (int k = 0; k < 256; k++) d1[nd1][k] = (expr); nd1++; }
    for (int i = 0; i < 37; i++) { nb_at(11, f_bits((uint64_t)c->q0[i]), t11); ADD_D1(t11[8 * k]); }
    for (int i = 0; i < 28; i++) { nb_at(8, f_bits((uint64_t)c->q1[i]), t8); ADD_D1(t8[k]); }
    for (int i = 0; i < 2; i++) { nb_at(11, pow2k(c->pins[i], 4), t11); ADD_D1(t11[8 * k]); }
    for (int i = 0; i < 6; i++) { nb_at(11, pow2k(c->pts[0][i], 3), t11); ADD_D1(t11[8 * k]); }
    { F *t13 = falloc(8192); for (int i = 0; i < 6; i++) { nb_at(13, c->pts[1][i], t13); ADD_D1(t13[32 * k]); } free(t13); }
    for (int i = 0; i < 5; i++) { nb_at(12, c->pts[2][i], t11); ADD_D1(t11[16 * k]); }
    for (int i = 0; i < 5; i++) { nb_at(11, c->pts[3][i], t11); ADD_D1(t11[8 * k]); }
    for (int i = 0; i < 2; i++) { nb_at(11, c->pin1[i], t11); ADD_D1(t11[8 * k]); }
    for (int i = 0; i < 5; i++) { nb_at(10, c->pts[4][i], t11); ADD_D1(t11[4 * k]); }
    for (int i = 0; i < 5; i++) { nb_at(9, c->pts[5][i], t11); ADD_D1(t11[2 * k]); }
    for (int i = 0; i < 5; i++) { nb_at(8, c->pts[6][i], t11); ADD_D1(t11[k]); }
    Ech *EK = ech_new(nd1, 256); F col[110]; int inK1[256]; memset(inK1, 0, sizeof inK1); int nK1 = 0, npadK = 0;
    for (int k = 0; k < 256; k++) { if (k >= 16 && k < 20) continue; for (int i = 0; i < nd1; i++) col[i] = d1[i][k]; if (ech_add(EK, col)) { inK1[k] = 1; nK1++; if (k < 16) npadK++; } }
    printf("D1: %d generators, rank on K_U = %d, pad blocks in K1 = %d (need 16), |K_mix| = %d (<= 92 needed)\n", nd1, nK1, npadK, nK1 - npadK);
    ech_free(EK);
    // left vertices
    int nL = 0, Lkind[LMAX], Lany[LMAX];
    for (int wd = 62; wd < 128; wd++) { adj[nL] = malloc(16 * sizeof(int)); adjc[nL] = malloc(16 * sizeof(int)); nadj[nL] = 0; for (int l = 0; l < 16; l++) { int p = 16 * wd + l; adj[nL][nadj[nL]] = p - 992; adjc[nL][nadj[nL]++] = p; } Lkind[nL] = 0; Lany[nL] = 16 * wd; nL++; }
    for (int k = 20; k < 256; k++) {
        if (inK1[k]) { for (int lp = 0; lp < 8; lp++) { adj[nL] = malloc(16 * sizeof(int)); adjc[nL] = malloc(16 * sizeof(int)); nadj[nL] = 0; for (int l = 0; l < 16; l++) { int j = 128 * k + 16 * lp + l; if (pad_of[j] >= 992) { adj[nL][nadj[nL]] = pad_of[j] - 992; adjc[nL][nadj[nL]++] = j; } } Lkind[nL] = 1; Lany[nL] = 128 * k + 16 * lp; nL++; } }
        else { adj[nL] = malloc(128 * sizeof(int)); adjc[nL] = malloc(128 * sizeof(int)); nadj[nL] = 0; for (int q = 0; q < 128; q++) { int j = 128 * k + q; if (pad_of[j] >= 992) { adj[nL][nadj[nL]] = pad_of[j] - 992; adjc[nL][nadj[nL]++] = j; } } Lkind[nL] = 2; Lany[nL] = 128 * k; nL++; }
    }
    for (int v = 0; v < 1056; v++) matchR[v] = -1; int msize = 0;
    for (int u = 0; u < nL; u++) { matchL[u] = -1; memset(seen, 0, sizeof seen); if (try_aug(u)) msize++; }
    int tdef = nL - msize;
    int *sigS = malloc((992 + nL) * sizeof(int)), *sig = malloc((992 + nL) * sizeof(int)); int nS = 0, nSg = 0;
    for (int j = 0; j < 992; j++) { sigS[nS++] = j; sig[nSg++] = j; }
    for (int u = 0; u < nL; u++) { if (matchL[u] >= 0) { sigS[nS++] = matchLc[u]; sig[nSg++] = matchLc[u]; } else sigS[nS++] = Lany[u]; }
    { // transversality of Sigma
        char cl[NPAD]; memset(cl, 0, NPAD); int ok = 1; for (int i = 0; i < nSg; i++) { int j = sig[i]; int clu = j < NPAD ? j : pad_of[j]; if (cl[clu]) ok = 0; cl[clu] = 1; }
        printf("matching: left %d, matched %d, deficiency t = %d; |Sigma*| = %d, |Sigma| = %d, Sigma partial transversal: %s\n", nL, msize, tdef, nS, nSg, ok ? "yes" : "NO"); }
    // ranks on Sigma*, Sigma
    F *bs = falloc(nS);
    Ech *ES = ech_new(nS, 1300), *Eg = ech_new(nSg, 1300);
    #define GS(r) for (int i_ = 0; i_ < nS; i_++) bs[i_] = (r)[sigS[i_]];
    #define Gs(r) for (int i_ = 0; i_ < nSg; i_++) bs[i_] = (r)[sig[i_]];
    for (int i = 0; i < M->nnc; i++) { GS(M->nc[i]); ech_add(ES, bs); Gs(M->nc[i]); ech_add(Eg, bs); }
    for (int s = 0; s < M->nsrc; s++) if (M->src[s].chosen) { src_row(M, &M->src[s], 0, row); GS(row); ech_add(ES, bs); Gs(row); ech_add(Eg, bs); }
    int rS_T = ES->n, rs_T = Eg->n;
    printf("Theorem F: rank(T|Sigma*) = %d vs rank_U(T) = %d : %s\n", rS_T, rU_T, rS_T == rU_T ? "EQUAL" : "DIFFERENT");
    // pad ranks of T'' = nc + O + lanes
    Ech *ET = ech_new(NPAD, 1300);
    for (int i = 0; i < M->nnc; i++) { compG(M->nc[i], g); ech_add(ET, g); }
    for (int s = 0; s < M->nsrc; s++) if (M->src[s].chosen) { src_row(M, &M->src[s], 0, row); compG(row, g); ech_add(ET, g); }
    int rTG = ET->n;
    printf("rank((nc+O)G) = %d\n", rTG);
    int allok = 1;
    for (int k = 0; k < nx; k++) {
        lanes_x(xs[k], ln); int gS = 0, gs = 0, gG = 0;
        for (int l = 0; l < 16; l++) { GS(ln[l]); gS += ech_add(ES, bs); Gs(ln[l]); gs += ech_add(Eg, bs); compG(ln[l], g); gG += ech_add(ET, g); }
        int dimLam = 16 - gS; int rk_Sig = rs_T + gs; int rk_G = rTG + gG; int ap = a + dx[k];
        int ds = rk_Sig - rk_G; if (ds < 0) ds = 0; int dd = rk_G - ap; if (dd < 0) dd = 0;
        int bound = 16 - dimLam - tdef - ds - dd;
        int ok = (dx[k] >= bound) && (rk_Sig >= rU_T + 16 - dimLam - tdef) && (gU[k] >= 16 - dimLam);
        if (!ok) allok = 0;
        printf("x=%d: d_x = %d | gain on U %d, on Sigma* %d (dim Lam_x = %d), rank(T''|Sigma) = %d, rank(T''G) = %d, a' = %d, delta_s = %d, delta_d = %d, bound 16-dimLam-t-ds-dd = %d : %s\n",
               xs[k], dx[k], gU[k], gS, dimLam, rk_Sig, rk_G, ap, ds, dd, bound, ok ? "chain holds" : "CHAIN VIOLATED");
        ech_trunc(ES, rS_T); ech_trunc(Eg, rs_T); ech_trunc(ET, rTG);
    }
    printf("SUMMARY rankU_nc=%d gO=%d a=%d a-rankU_nc=%d t=%d TheoremF=%s chain=%s d_x0=%d  (%.0fs)\n", rU_nc, gO, a, a - rU_nc, tdef, rS_T == rU_T ? "ok" : "FAIL", allok ? "ok" : "FAIL", dx[0], omp_get_wtime() - t0);
    return 0;
}
