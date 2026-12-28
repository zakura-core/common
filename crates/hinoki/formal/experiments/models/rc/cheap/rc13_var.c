// rc13.c (rc-cheap line; own code): the positional word-level check RC13 for the key-switch authorization geometry
//   Policy::new(13, [4,7], 13, 3, 3692, Some([12,11])), PAD_WORDS = 3072: N = 8192, 64 final blocks, pads = blocks [0,24),
//   zero blocks [24,35), mixed blocks [35,64); word a = 8k + l'; A_U = 424 words on the 53 blocks of K_U.
// Modes:
//   mode=pos   : per instance (positions from a spec, challenges from the seed): RC13 (reduced, 7 x (53-r1) columns),
//                the direct 419 x 424 word-level test (definition of "the 7 targets are independent modulo S_w at this point"),
//                optionally (u=1) the exact ranks on U of nc and of T = nc + 13 O_s (rank equality of Lemma 5.1).
//   mode=cost  : multiplication and byte counts of RC13 on one instance.
#include "gf.h"
#define NB 64
#define KB 35
#ifndef PADB
#define PADB 24
#endif
#ifndef NKU
#define NKU 53
#endif
#ifndef NWU
#define NWU 424
#endif
#define Q0 58
#define Q1 33
#define NS 5
#define NN 8192
typedef struct { G x[7], zh[2], pin[2], pt[7][NS]; } Chal;
static int KU[NKU];
static G eps[7][2], e0[16], e1[8];
static G eqlow(int base, int nb, int j){ G r = g1(); for (int h = 0; h < nb; h++) r = gmul(r, eps[base + h][(j >> h) & 1]); return r; }
static void set_eps(const Chal *c){ for (int g = 0; g < 7; g++){ eps[g][0] = gadd(g1(), c->x[g]); eps[g][1] = c->x[g]; }
  for (int l = 0; l < 16; l++) e0[l] = eqlow(0, 4, l); for (int l = 0; l < 8; l++) e1[l] = eqlow(4, 3, l); }
// a word-level functional in tensor form: u (lane' vector, 8) (x) w (block vector, 64 blocks; only K_U is used)
typedef struct { G u[8], w[NB]; } WT;
// u (x) w with w = X_{k << sh}(z), u given by the caller
static void blk(G *w, const G *S, int sh){ G T[1 << 13]; int bits = 6 + sh; x_table(S, bits, T); for (int k = 0; k < NB; k++) w[k] = T[k << sh]; }
// --- generators of S_w other than final words and opened level-1 lanes (95 of them), and the 7 targets -------------------
static int build_rest(const Chal *c, const int *pos0, WT *out){ int n = 0; G S[13], T8[8];
  for (int p = 0; p < Q0; p++){ sub_vals(gbits((u64)pos0[p]), S, 13); x_table(S, 3, T8); memcpy(out[n].u, T8, sizeof T8); blk(out[n].w, S, 3); n++; }   // X_{8k+l'}(alpha_p)
  for (int i = 0; i < NS + 2; i++){ G z = i < NS ? c->pt[3][i] : c->pin[i - NS]; sub_vals(z, S, 13); x_table(S, 3, T8); memcpy(out[n].u, T8, sizeof T8); blk(out[n].w, S, 3); n++; } // fold-3 slices, pins
  for (int g = 0; g < 3; g++) for (int i = 0; i < NS; i++){ sub_vals(c->pt[4 + g][i], S, 13); G T[8]; x_table(S, 3, T);
      for (int b = 0; b < 2; b++){ WT *r = &out[n++]; blk(r->w, S, 2 - g);
        for (int l = 0; l < 8; l++) r->u[l] = (((l >> g) & 1) == b) ? gmul(eqlow(4, g, l & ((1 << g) - 1)), T[l >> (g + 1)]) : g0(); } }
  return n; }
static int build_targets(const Chal *c, WT *out){ int n = 0; G S[13], T[16];
  for (int i = 0; i < 2; i++){ sub_vals(c->pt[2][i], S, 13); x_table(S, 4, T); for (int l = 0; l < 8; l++) out[n].u[l] = T[2 * l]; blk(out[n].w, S, 4); n++; }   // X_{16k+2l'}(z)
  for (int i = 0; i < 2; i++){ sub_vals(c->pt[3][i], S, 13); x_table(S, 3, T); for (int l = 0; l < 8; l++) out[n].u[l] = (l & 1) ? T[l - 1] : g0(); blk(out[n].w, S, 3); n++; } // level 4
  for (int i = 0; i < 3; i++){ sub_vals(c->pt[4][i], S, 13); x_table(S, 2, T); for (int l = 0; l < 8; l++) out[n].u[l] = ((l >> 1) & 1) ? gmul(eps[4][l & 1], T[(l >> 1) - 1]) : g0(); blk(out[n].w, S, 2); n++; } // level 5
  return n; }
// --- RC13: the reduced check ------------------------------------------------------------------------------------------
// returns 1 = pass, 0 = reject; *r1 = rank of the 33 opened level-1 block slices on K_U, *dS = rank of the 95 generators
// in the quotient, *add = number of targets independent modulo them (pass iff 7 and (N))
static int rc13(const Chal *c, const int *pos0, const int *pos1, int *r1o, int *dSo, int *addo, size_t *bytes){
  for (int g = 0; g < 7; g++) if (gz(c->x[g]) || geq(c->x[g], g1())) return 0;      // (N)
  set_eps(c);
  // step 1: reduced row echelon form of B1 = (X_k(beta_q))_{q, k in K_U}
  static G M[Q1][NKU]; G S[13], T[64]; int piv[Q1], r1 = 0; char isp[NKU]; memset(isp, 0, sizeof isp);
  for (int q = 0; q < Q1; q++){ sub_vals(gbits((u64)pos1[q]), S, 13); x_table(S, 6, T); for (int j = 0; j < NKU; j++) M[q][j] = T[KU[j]]; }
  for (int col = 0; col < NKU && r1 < Q1; col++){ int p = -1; for (int i = r1; i < Q1; i++) if (!gz(M[i][col])){ p = i; break; }
    if (p < 0) continue; if (p != r1) for (int j = 0; j < NKU; j++){ G t = M[p][j]; M[p][j] = M[r1][j]; M[r1][j] = t; }
    G iv = ginv(M[r1][col]); for (int j = 0; j < NKU; j++) M[r1][j] = gmul(M[r1][j], iv);
    for (int i = 0; i < Q1; i++) if (i != r1 && !gz(M[i][col])){ G f = M[i][col]; for (int j = 0; j < NKU; j++) M[i][j] = gadd(M[i][j], gmul(f, M[r1][j])); }
    piv[r1++] = col; isp[col] = 1; }
  int fr[NKU], nf = 0; for (int j = 0; j < NKU; j++) if (!isp[j]) fr[nf++] = j;
  // step 2: lane quotient F^8 / F e1: u -> (u[l] + (e1[l]/e1[0]) u[0])_{l = 1..7}
  G cl[8], i0 = ginv(e1[0]); for (int l = 1; l < 8; l++) cl[l] = gmul(e1[l], i0);
  int C = 7 * nf; Ech e; ech_new(&e, C, 95 + 7); G *v = malloc(sizeof(G) * C);
  static WT gen[95 + 7]; int ng = build_rest(c, pos0, gen); int nt = build_targets(c, gen + ng);
  int dS = 0, add = 0;
  for (int i = 0; i < ng + nt; i++){ const WT *t = &gen[i]; G lam[7], pw[NKU];
    for (int l = 1; l < 8; l++) lam[l - 1] = gadd(t->u[l], gmul(cl[l], t->u[0]));
    for (int j = 0; j < nf; j++){ G s = t->w[KU[fr[j]]]; for (int a = 0; a < r1; a++) s = gadd(s, gmul(t->w[KU[piv[a]]], M[a][fr[j]])); pw[j] = s; }
    for (int l = 0; l < 7; l++) for (int j = 0; j < nf; j++) v[l * nf + j] = gmul(lam[l], pw[j]);
    int ind = ech_add(&e, v, 1); if (i < ng) dS += ind; else add += ind; }
  if (bytes) *bytes = sizeof(G) * ((size_t)C * (95 + 7) + (size_t)Q1 * NKU + C) + sizeof(WT) * (95 + 7);
  ech_free(&e); free(v); if (r1o) *r1o = r1; if (dSo) *dSo = dS; if (addo) *addo = add; return add == nt; }
// --- direct word-level test: all 412 generators of S_w and the 7 targets on the 424 words of A_U ------------------------
static void wt_vec(const WT *t, G *v){ for (int j = 0; j < NKU; j++) for (int l = 0; l < 8; l++) v[8 * j + l] = gmul(t->u[l], t->w[KU[j]]); }
// drop = 1: S_w' (without lane 0 of each opened level-1 row and without the b = 1 row of each fold-6 point): 374 rows
static int direct(const Chal *c, const int *pos0, const int *pos1, int drop, int *dSo, int *addo){
  set_eps(c); Ech e; ech_new(&e, NWU, NWU); G v[NWU]; int dS = 0, add = 0; G S[13], T[64];
  for (int j = 0; j < NKU; j++){ memset(v, 0, sizeof v); for (int l = 0; l < 8; l++) v[8 * j + l] = e1[l]; dS += ech_add(&e, v, 1); }       // final words
  for (int q = 0; q < Q1; q++){ sub_vals(gbits((u64)pos1[q]), S, 13); x_table(S, 6, T);
    for (int l = drop ? 1 : 0; l < 8; l++){ memset(v, 0, sizeof v); for (int j = 0; j < NKU; j++) v[8 * j + l] = T[KU[j]]; dS += ech_add(&e, v, 1); } }  // opened level-1 lanes
  static WT gen[95 + 7]; int ng = build_rest(c, pos0, gen); int nt = build_targets(c, gen + ng);
  for (int i = 0; i < ng; i++){ if (drop && i >= ng - 10 && ((i - (ng - 10)) & 1)) continue; wt_vec(&gen[i], v); dS += ech_add(&e, v, 1); }
  for (int i = 0; i < nt; i++){ wt_vec(&gen[ng + i], v); add += ech_add(&e, v, 1); }
  ech_free(&e); if (dSo) *dSo = dS; if (addo) *addo = add; return add == nt; }
// --- exact ranks on U: rank_U(nc) and rank_U(T), T = nc + 13 O_s (own implementation of the tensor table of r3k-rederive.md
//     section 3 at this geometry).  span(nc) contains F^16 (x) E, E = span of the 58 opened level-0 word slices, so
//     rank_U(X) = 16 dim E + rank of the other rows in F^16 (x) (F^424 / E): an exact computation, not a sampling one.
typedef struct { G L[16]; WT t; int fin, k0; } UR;
static void ranks_U(const Chal *c, const int *pos0, const int *pos1, int *rnc, int *rT){
  set_eps(c); static UR R[420], O[13]; int n = 0, no = 0; G S[13], T[64], zp;
  // header pins: lane z^l, slice X_a(z^16); O (level 0): [l odd] z^(l-1)
  for (int p = 0; p < 2; p++){ G z = c->zh[p], ze = z; for (int i = 0; i < 4; i++) ze = gmul(ze, ze); sub_vals(ze, S, 13); UR *r = &R[n++]; memset(r, 0, sizeof *r);
    zp = g1(); for (int l = 0; l < 16; l++){ r->L[l] = zp; zp = gmul(zp, z); } x_table(S, 3, T); memcpy(r->t.u, T, 8 * sizeof(G)); blk(r->t.w, S, 3);
    UR *o = &O[no++]; *o = *r; for (int l = 0; l < 16; l++) o->L[l] = (l & 1) ? r->L[l - 1] : g0(); }
  for (int f = 0; f < 4; f++) for (int i = 0; i < NS; i++){ G z = c->pt[f][i]; UR base; memset(&base, 0, sizeof base);
      if (f == 0){ G ze = z; for (int t = 0; t < 3; t++) ze = gmul(ze, ze); sub_vals(ze, S, 13); x_table(S, 3, T); memcpy(base.t.u, T, 8 * sizeof(G)); blk(base.t.w, S, 3); }
      else { sub_vals(z, S, 13); x_table(S, 6, T); for (int l = 0; l < 8; l++) base.t.u[l] = T[l << (3 - f)]; blk(base.t.w, S, 6 - f); }
      G zpw[8]; zp = g1(); for (int j = 0; j < 8; j++){ zpw[j] = zp; zp = gmul(zp, z); }
      if (f < 3) for (int b = 0; b < 2; b++){ UR *r = &R[n++]; *r = base;
        for (int l = 0; l < 16; l++){ if (f == 0) r->L[l] = ((l & 1) == b) ? zpw[l >> 1] : g0();
          else r->L[l] = (((l >> f) & 1) == b) ? gmul(eqlow(0, f, l & ((1 << f) - 1)), T[l >> (f + 1)]) : g0(); } }
      else for (int b = 0; b < 2; b++){ UR *r = &R[n++]; *r = base; for (int l = 0; l < 16; l++) r->L[l] = (((l >> 3) & 1) == b) ? eqlow(0, 3, l & 7) : g0(); }   // X_0 = 1
      if (i < 2){ UR *o = &O[no++]; *o = base; int L = f + 1;
        if (f == 0){ for (int l = 0; l < 16; l++) o->L[l] = ((l >> 1) & 1) ? gmul(eps[0][l & 1], zpw[(l >> 1) - 1]) : g0(); }
        else if (f < 3){ for (int l = 0; l < 16; l++) o->L[l] = ((l >> L) & 1) ? gmul(eqlow(0, L, l & ((1 << L) - 1)), T[(l >> L) - 1]) : g0(); }
        else { memcpy(o->L, e0, sizeof e0); for (int l = 0; l < 8; l++) o->t.u[l] = (l & 1) ? T[l - 1] : g0(); } } }
  static WT gen[95 + 7]; int ng = build_rest(c, pos0, gen); int nt = build_targets(c, gen + ng);
  for (int i = Q0 + NS; i < ng; i++){ UR *r = &R[n++]; memset(r, 0, sizeof *r); memcpy(r->L, e0, sizeof e0); r->t = gen[i]; }              // pins, fold-4/5/6 rows: e0 (x) .
  for (int i = 4; i < nt; i++){ UR *o = &O[no++]; memset(o, 0, sizeof *o); memcpy(o->L, e0, sizeof e0); o->t = gen[ng + i]; }                // level-5 O_s
  for (int j = 0; j < NKU; j++){ UR *r = &R[n++]; memset(r, 0, sizeof *r); memcpy(r->L, e0, sizeof e0); r->fin = 1; r->k0 = KU[j]; }
  for (int q = 0; q < Q1; q++){ sub_vals(gbits((u64)pos1[q]), S, 13); x_table(S, 6, T);
    for (int l = 0; l < 8; l++){ UR *r = &R[n++]; memset(r, 0, sizeof *r); memcpy(r->L, e0, sizeof e0); r->t.u[l] = g1(); memcpy(r->t.w, T, sizeof(G) * NB); } }
  if (no != 13 || n != 2 + 40 + 32 + NKU + 8 * Q1){ fprintf(stderr, "row count %d %d\n", n, no); exit(4); }
  // E in reduced row echelon form
  static G EM[Q0][NWU]; int ep[Q0], dE = 0; char isp[NWU]; memset(isp, 0, sizeof isp);
  for (int p = 0; p < Q0; p++) wt_vec(&gen[p], EM[p]);
  for (int col = 0; col < NWU && dE < Q0; col++){ int p = -1; for (int i = dE; i < Q0; i++) if (!gz(EM[i][col])){ p = i; break; }
    if (p < 0) continue; if (p != dE) for (int j = 0; j < NWU; j++){ G t = EM[p][j]; EM[p][j] = EM[dE][j]; EM[dE][j] = t; }
    G iv = ginv(EM[dE][col]); for (int j = 0; j < NWU; j++) EM[dE][j] = gmul(EM[dE][j], iv);
    for (int i = 0; i < Q0; i++) if (i != dE && !gz(EM[i][col])){ G f = EM[i][col]; for (int j = 0; j < NWU; j++) EM[i][j] = gadd(EM[i][j], gmul(f, EM[dE][j])); }
    ep[dE++] = col; isp[col] = 1; }
  int fr[NWU], nf = 0; for (int j = 0; j < NWU; j++) if (!isp[j]) fr[nf++] = j;
  G ce[16], ie0 = ginv(e0[0]); for (int l = 1; l < 16; l++) ce[l] = gmul(e0[l], ie0);
  int C = 16 * nf; Ech e; ech_new(&e, C, n + 13); G *v = malloc(sizeof(G) * C), wv[NWU], pw[NWU]; int r0 = 0, r13 = 0;
  for (int i = 0; i < n + 13; i++){ const UR *r = i < n ? &R[i] : &O[i - n];
    if (r->fin){ memset(wv, 0, sizeof wv); for (int j = 0; j < NKU; j++) if (KU[j] == r->k0) for (int l = 0; l < 8; l++) wv[8 * j + l] = e1[l]; } else wt_vec(&r->t, wv);
    for (int j = 0; j < nf; j++){ G s = wv[fr[j]]; for (int a = 0; a < dE; a++) if (!gz(wv[ep[a]])) s = gadd(s, gmul(wv[ep[a]], EM[a][fr[j]])); pw[j] = s; }
    // invertible change of lane coordinates (a column operation, rank-preserving): Lt[l-1] = L[l] + (e0[l]/e0[0]) L[0], Lt[15] = L[0];
    // rows of the form e0 (x) g are then supported on the last block of nf columns only, which makes the elimination cheap
    G Lt[16]; for (int l = 1; l < 16; l++) Lt[l - 1] = gadd(r->L[l], gmul(ce[l], r->L[0])); Lt[15] = r->L[0];
    for (int l = 0; l < 16; l++) for (int j = 0; j < nf; j++) v[l * nf + j] = gz(Lt[l]) ? g0() : gmul(Lt[l], pw[j]);
    int ind = ech_add(&e, v, 1); if (i < n) r0 += ind; else r13 += ind; }
  ech_free(&e); free(v); *rnc = 16 * dE + r0; *rT = *rnc + r13; }
// --- position families (same specification language and generator as rp/ks13/ks13.c gen_pos, to reproduce its position sets) ---
static void gen_pos(const char *spec, int *out, int n){ char used[NN]; memset(used, 0, sizeof used); int m = 0; char buf[512]; strncpy(buf, spec, 511); buf[511] = 0;
  for (char *it = strtok(buf, ","); it; it = strtok(NULL, ",")){ long a = 0, b = 0, c = 0; char nm[16]; sscanf(it, "%15[a-z]:%ld:%ld:%ld", nm, &a, &b, &c);
    if (!strcmp(nm, "lo")){ for (long i = 0; i < a && m < n; i++) if (!used[i]){ used[i] = 1; out[m++] = (int)i; } }
    else if (!strcmp(nm, "rng")){ for (long i = a; i < a + b && m < n; i++) if (i < NN && !used[i]){ used[i] = 1; out[m++] = (int)i; } }
    else if (!strcmp(nm, "mul")){ for (long i = 0; i < b && m < n; i++){ long x = (i << a) % NN; if (!used[x]){ used[x] = 1; out[m++] = (int)x; } } }
    else if (!strcmp(nm, "top")){ for (long i = 0; i < a && m < n; i++){ long x = NN - 1 - i; if (!used[x]){ used[x] = 1; out[m++] = (int)x; } } }
    else if (!strcmp(nm, "sub")){ long cnt = 0; while (cnt < b && m < n){ long x = (long)(rnd64() & ((1UL << a) - 1)); if (!used[x]){ used[x] = 1; out[m++] = (int)x; cnt++; } } }
    else if (!strcmp(nm, "aff")){ u64 gens[13]; u64 off = rnd64() % NN; for (int i = 0; i < a; i++) gens[i] = rnd64() % NN; long cnt = 0, tries = 0;
      while (cnt < b && m < n && tries++ < 100000){ u64 x = off, sel = rnd64(); for (int i = 0; i < a; i++) if ((sel >> i) & 1) x ^= gens[i]; if (!used[x]){ used[x] = 1; out[m++] = (int)x; cnt++; } } }
    else if (!strcmp(nm, "list")){ char *p = strchr(it, ':'); while (p && m < n){ long x = atol(p + 1); if (x >= 0 && x < NN && !used[x]){ used[x] = 1; out[m++] = (int)x; } p = strchr(p + 1, ':'); } }
    else if (!strcmp(nm, "rand")){ }
    else { fprintf(stderr, "bad pos item %s\n", it); exit(2); } }
  while (m < n){ long x = (long)(rnd64() % NN); if (!used[x]){ used[x] = 1; out[m++] = (int)x; } } }
static const char *arg_s(int c, char **v, const char *k, const char *d){ size_t L = strlen(k); for (int i = 1; i < c; i++) if (!strncmp(v[i], k, L) && v[i][L] == '=') return v[i] + L + 1; return d; }
static long arg_i(int c, char **v, const char *k, long d){ const char *s = arg_s(c, v, k, NULL); return s ? atol(s) : d; }
int main(int argc, char **argv){
  basis_init(); if (!gf_selftest()){ printf("SELFTEST FAIL\n"); return 1; }
  { int j = 0; for (int k = 0; k < NB; k++) if (k < PADB || k >= KB) KU[j++] = k; }
  const char *mode = arg_s(argc, argv, "mode", "pos"); long seed0 = arg_i(argc, argv, "seed", 1), trials = arg_i(argc, argv, "trials", 1);
  const char *p0s = arg_s(argc, argv, "pos0", "rand"), *p1s = arg_s(argc, argv, "pos1", "rand"); int doU = (int)arg_i(argc, argv, "u", 0), verbose = (int)arg_i(argc, argv, "v", 0);
  int doD = (int)arg_i(argc, argv, "direct", 1); long cs = arg_i(argc, argv, "cseed", -1);
  long n = 0, npass = 0, ndis = 0, nUbad = 0, nUrun = 0; static int pos0[Q0], pos1[Q1]; Chal c;
  if (!strcmp(mode, "dump")){   // one HNKX4 dump of the executing prover (replay harness, mode=x5-run dump=1): real mixer, challenges, positions
    const char *fn = arg_s(argc, argv, "file", NULL); FILE *fp = fopen(fn, "rb"); if (!fp){ printf("open\n"); return 1; } char magic[8]; if (fread(magic, 8, 1, fp) != 1 || memcmp(magic, "HNKX4", 5)){ printf("magic\n"); return 1; }
    #define RDU() ({ u64 x_; if (fread(&x_, 8, 1, fp) != 1){ printf("eof\n"); return 1; } x_; })
    #define RDF() ({ G x_; if (fread(&x_, 16, 1, fp) != 1){ printf("eof\n"); return 1; } x_; })
    u64 hd[13]; for (int i = 0; i < 13; i++) hd[i] = RDU();
    if (hd[0] != 13 || hd[3] != 3692 || hd[4] != 3072 || hd[5] != 4500 || hd[6] != 4480 || hd[7] != 128){ printf("geometry mismatch\n"); return 1; }
    for (int i = 0; i < 7; i++) if (RDU() != NS){ printf("sample counts\n"); return 1; }
    static int pi_[NN]; int nmix = (int)RDU(); if (nmix != NN - 4480){ printf("nmix\n"); return 1; } for (int j = 0; j < NN; j++) pi_[j] = -1;
    int minpad = 3072; for (int i = 0; i < nmix; i++){ int pos = (int)RDU(), pad = (int)RDU(); (void)RDF(); pi_[pos] = pad; if (pad < minpad) minpad = pad; }
    for (int i = 0; i < 3692; i++) (void)RDF();
    int nch = (int)RDU(); G *ch = malloc(sizeof(G) * nch); for (int i = 0; i < nch; i++) ch[i] = RDF();
    if ((int)RDU() != Q0){ printf("q0\n"); return 1; } for (int i = 0; i < Q0; i++) pos0[i] = (int)RDU(); if ((int)RDU() != Q1){ printf("q1\n"); return 1; } for (int i = 0; i < Q1; i++) pos1[i] = (int)RDU();
    int nrh = (int)RDU(), hrank = (int)RDU(); G *MH = malloc(sizeof(G) * (size_t)nrh * 3072); if (fread(MH, 16, (size_t)nrh * 3072, fp) != (size_t)nrh * 3072){ printf("eof matrix\n"); return 1; } fclose(fp);
    int k = 0; c.zh[0] = ch[k++]; c.zh[1] = ch[k++]; k += 3;
    for (int f = 0; f < 4; f++){ for (int i = 0; i < NS; i++) c.pt[f][i] = ch[k++]; c.x[f] = ch[k++]; k += NS + 1; }
    c.pin[0] = ch[k++]; c.pin[1] = ch[k++]; k += 3 + Q0;
    for (int f = 4; f < 7; f++){ for (int i = 0; i < NS; i++) c.pt[f][i] = ch[k++]; c.x[f] = ch[k++]; k += NS + 1; }
    if (k != nch || nrh != 1344){ printf("challenge count %d vs %d rows %d\n", k, nch, nrh); return 1; }
    // M13 on the prover's pad selection: 232 mixed words + 112 pad words into the pads [1280,3072)
    static int mr[3072]; static int seen[3072]; int st = 0, matched = 0, deadw = 0; for (int p = 0; p < 3072; p++) mr[p] = -1;
    int aug(int u){ for (int e2 = 0; e2 < 16; e2++){ int p = u < 232 ? pi_[4480 + 128 * (u / 8) + 16 * (u % 8) + e2] : 16 * (80 + u - 232) + e2; if (p < 1280 || seen[p] == st) continue; seen[p] = st;
        if (mr[p] < 0 || aug(mr[p])){ mr[p] = u; return 1; } } return 0; }
    for (int u = 0; u < 344; u++){ st++; matched += aug(u); }
    for (int u = 0; u < 232; u++){ int any = 0; for (int e2 = 0; e2 < 16; e2++) if (pi_[4480 + 128 * (u / 8) + 16 * (u % 8) + e2] >= 1280) any = 1; deadw += !any; }
    int r1, dQ, addQ, dS, addD, rnc, rT; int okR = rc13(&c, pos0, pos1, &r1, &dQ, &addQ, NULL); int okD = direct(&c, pos0, pos1, 0, &dS, &addD); ranks_U(&c, pos0, pos1, &rnc, &rT);
    Ech e; ech_new(&e, 3072, 1344); int rk = 0; for (int i = 0; i < 1344; i++) rk += ech_add(&e, &MH[(size_t)i * 3072], 1); ech_free(&e);
    printf("DUMP %s | least selected pad %d | M13: matched %d of 344 => %s (dead words %d) | RC13: r1=%d quotient-rank=%d targets-add=%d => %s | direct: dim S_w=%d targets-add=%d (%s) | U: rank_U(nc)=%d rank_U(T)=%d | prover matrix (1344 x 3072): harness rank %d, own rank %d (n - k* = 1294)\n",
      fn, minpad, matched, matched == 344 ? "PASS" : "REJECT", deadw, r1, dQ, addQ, okR ? "PASS" : "REJECT", dS, addD, okD == okR ? "agrees" : "DISAGREES", rnc, rT, hrank, rk);
    return 0; }
  for (long seed = seed0; seed < seed0 + trials; seed++){
    RS = 0xC0FFEE00ULL + (u64)seed * 7919; gen_pos(p0s, pos0, Q0); gen_pos(p1s, pos1, Q1);
    if (cs >= 0) RS = 0xABCDEF1234ULL + (u64)cs * 104729;
    for (int g = 0; g < 7; g++) c.x[g] = grand_gen(); for (int p = 0; p < 2; p++){ c.zh[p] = grand(); c.pin[p] = grand(); }
    for (int f = 0; f < 7; f++) for (int i = 0; i < NS; i++) c.pt[f][i] = grand();
    if (!strcmp(mode, "cost")){ unsigned long long m0 = MULCNT; size_t by = 0; int r1, dS, add; int ok = rc13(&c, pos0, pos1, &r1, &dS, &add, &by);
      printf("COST seed=%ld: RC13 %s | field multiplications %llu | working memory %zu bytes (echelon %d x %d, B1 33 x 53, 102 tensor generators)\n", seed, ok ? "pass" : "reject", MULCNT - m0, by, 102, 7 * (NKU - r1)); continue; }
    int r1 = -1, dQ = -1, addQ = -1, dS = -1, addD = -1, dS2 = -1, addD2 = -1; int okR = rc13(&c, pos0, pos1, &r1, &dQ, &addQ, NULL); int okD = -1, okD2 = -1;
    if (doD){ okD = direct(&c, pos0, pos1, 0, &dS, &addD); okD2 = direct(&c, pos0, pos1, 1, &dS2, &addD2); if (okD != okR || addD != addQ || okD2 != okD || dS2 != dS) ndis++; }
    int rnc = -1, rT = -1; if (doU){ ranks_U(&c, pos0, pos1, &rnc, &rT); nUrun++; if ((rT == rnc + 13) != okR) nUbad++; }
    n++; npass += okR;
    if (verbose || !okR || (doD && (okD != okR)) || (doU && ((rT == rnc + 13) != okR)))
      printf("POS seed=%ld pos0=%s pos1=%s cseed=%ld | RC13: r1=%d quotient-rank=%d targets-add=%d => %s | direct: dim S_w=%d (S_w' %d) targets-add=%d (%d) | U: rank_U(nc)=%d rank_U(T)=%d (diff %d)\n",
        seed, p0s, p1s, cs, r1, dQ, addQ, okR ? "PASS" : "REJECT", dS, dS2, addD, addD2, rnc, rT, rT - rnc);
    if (verbose > 1){ printf("  pos0:"); for (int i = 0; i < Q0; i++) printf(" %d", pos0[i]); printf("\n  pos1:"); for (int i = 0; i < Q1; i++) printf(" %d", pos1[i]); printf("\n"); }
    fflush(stdout); }
  if (strcmp(mode, "cost")) printf("SUMMARY seeds=%ld..%ld pos0=%s pos1=%s instances=%ld RC13-pass=%ld RC13-reject=%ld | reduced-vs-direct disagreements=%ld (direct run: %d) | U run=%ld, (rank_U(T)=rank_U(nc)+13) != RC13 verdict: %ld\n",
    seed0, seed0 + trials - 1, p0s, p1s, n, npass, n - npass, ndis, doD, nUrun, nUbad);
  return 0; }
