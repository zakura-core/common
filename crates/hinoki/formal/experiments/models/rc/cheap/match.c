// match.c (rc-cheap line; own code): the matching checks on the pad selection.
//   mode=m13 : key-switch authorization (N = 2^13, 29 mixed blocks).  Graph of system (W): left = the 112 pad words [80,192)
//              and the 232 mixed words; right = the 1,792 pads [1280,3072); a pad word is joined to its own 16 pads, a mixed
//              word to the pads of its 16 coordinates that are >= 1280.  Check M13 = a left-saturating matching exists.
//   mode=m16 : N = 2^16 / 2^17 (128 final lanes).  Graph of Theorem U: reserve R0 = lanes {0,8..15} of the pad words < nu and
//              lanes 1..7 of the pad words < nu7; left = pad words [nu,192), the 8 words of each block of K_mix, one vertex
//              per other mixed block; right = pads outside R0.  K_mix = greedy column-basis completion of the block slices
//              (challenge and positional) from [0,24), computed exactly over GF(2^128).  kmix=all: every mixed block in K_mix
//              (the seed-only graph H(seed) of Corollary S; needs 8B + 192 - nu <= 3072 - |R0|).
//   The pad selection is drawn from the ideal per-lane law: stock (candidates = pads not congruent to the lane) or
//   rule P_80 (candidates additionally >= 1280).
#include "gf.h"
#define PADS 3072
#define FL 128
static int NBLK, KBLK, B, LOGN;            // blocks, first mixed block, mixed blocks
static uint16_t *PI;                        // PI[i*128 + lane] = pad of the coordinate (block KBLK+i, final lane)
static void draw_mixer(int lo){ static int cand[PADS];
  for (int lam = 0; lam < FL; lam++){ int nc = 0; for (int p = lo; p < PADS; p++) if (p % FL != lam) cand[nc++] = p;
    for (int i = 0; i < B; i++){ int j = i + (int)(rnd64() % (u64)(nc - i)); int t = cand[i]; cand[i] = cand[j]; cand[j] = t; PI[i * FL + lam] = (uint16_t)cand[i]; } } }
// --- bipartite matching (Kuhn's augmenting paths).  Left vertex types: 0 = pad word a, 1 = mixed word (i, l'), 2 = mixed block i
typedef struct { int type, a, i, lp; } LV;
static LV *LVX; static int NL; static int16_t matchR[PADS]; static int vis[PADS], stamp; static char inR[PADS];
static int nadj(const LV *v){ return v->type == 2 ? 128 : 16; }
static int adj(const LV *v, int e){ if (v->type == 0) return 16 * v->a + e; if (v->type == 1) return PI[v->i * FL + 16 * v->lp + e]; return PI[v->i * FL + e]; }
static int try_aug(int u){ const LV *v = &LVX[u]; int n = nadj(v);
  for (int e = 0; e < n; e++){ int p = adj(v, e); if (inR[p] || vis[p] == stamp) continue; vis[p] = stamp;
    if (matchR[p] < 0 || try_aug(matchR[p])){ matchR[p] = (int16_t)u; return 1; } }
  return 0; }
static int saturating(void){ memset(matchR, -1, sizeof matchR); int m = 0; for (int u = 0; u < NL; u++){ stamp++; m += try_aug(u); } return m; }
static const char *arg_s(int c, char **v, const char *k, const char *d){ size_t L = strlen(k); for (int i = 1; i < c; i++) if (!strncmp(v[i], k, L) && v[i][L] == '=') return v[i] + L + 1; return d; }
static long arg_i(int c, char **v, const char *k, long d){ const char *s = arg_s(c, v, k, NULL); return s ? atol(s) : d; }
// --- K_mix for N = 2^16 / 2^17 ------------------------------------------------------------------------------------------
static int kmix_greedy(int Q0, int Q1, const int *s, char *inK){  // returns |K_mix|; random honest positions and challenges from RS
  int nsl = 0, NK = 24 + B; static G *SL; if (!SL) SL = malloc(sizeof(G) * 128 * 1100); G S[MAXLOG]; static G T[1 << 16];
  #define SLICE(z, sh) do { sub_vals((z), S, LOGN); int bits = (LOGN - 7) + (sh); x_table(S, bits, T); for (int j = 0; j < NK; j++){ int k = j < 24 ? j : KBLK + (j - 24); SL[(size_t)nsl * 1100 + j] = T[(size_t)k << (sh)]; } nsl++; } while (0)
  for (int p = 0; p < 2; p++){ G z = grand(); for (int i = 0; i < 4; i++) z = gmul(z, z); SLICE(z, 3); }
  for (int f = 0; f < 7; f++) for (int i = 0; i < s[f]; i++){ G z = grand(); if (f == 0){ for (int t = 0; t < 3; t++) z = gmul(z, z); SLICE(z, 3); } else if (f < 4) SLICE(z, 6 - f); else SLICE(z, 6 - f); }
  for (int p = 0; p < 2; p++){ G z = grand(); SLICE(z, 3); }
  { static char used[1 << 19]; int R0 = 1 << (LOGN + 2), R1 = 1 << (LOGN + 1); memset(used, 0, sizeof used);
    for (int p = 0; p < Q0; ){ int x = (int)(rnd64() % (u64)R0); if (used[x]) continue; used[x] = 1; p++; SLICE(gbits((u64)x), 3); }
    memset(used, 0, sizeof used);
    for (int q = 0; q < Q1; ){ int x = (int)(rnd64() % (u64)R1); if (used[x]) continue; used[x] = 1; q++; SLICE(gbits((u64)x), 0); } }
  // greedy column basis: column j is the vector (SL[r][j])_r in F^nsl
  Ech e; ech_new(&e, nsl, nsl); G v[128]; int nk = 0, r24 = 0; memset(inK, 0, B);
  for (int j = 0; j < NK && e.n < nsl; j++){ for (int r = 0; r < nsl; r++) v[r] = SL[(size_t)r * 1100 + j]; int ind = ech_add(&e, v, 1); if (j < 24) r24 += ind; else if (ind){ inK[j - 24] = 1; nk++; } }
  ech_free(&e); if (r24 != 24){ fprintf(stderr, "blocks [0,24) not independent (rank %d)\n", r24); } return nk; }
int main(int argc, char **argv){
  basis_init(); if (!gf_selftest()){ printf("SELFTEST FAIL\n"); return 1; }
  const char *mode = arg_s(argc, argv, "mode", "m13"); long trials = arg_i(argc, argv, "trials", 1000), seed = arg_i(argc, argv, "seed", 1);
  int lo = !strcmp(arg_s(argc, argv, "law", "stock"), "rulep") ? 1280 : 0; int force = (int)arg_i(argc, argv, "force", 0);
  RS = 0x5EED0000ULL + (u64)seed * 1000003ULL;
  if (!strcmp(mode, "m13")){ NBLK = 64; KBLK = 35; B = 29; PI = malloc(2 * B * FL); LVX = malloc(sizeof(LV) * 400); NL = 0;
    for (int i = 0; i < B; i++) for (int lp = 0; lp < 8; lp++){ LV v = {1, 0, i, lp}; LVX[NL++] = v; }
    for (int a = 80; a < 192; a++){ LV v = {0, a, 0, 0}; LVX[NL++] = v; }
    memset(inR, 0, sizeof inR); for (int p = 0; p < 1280; p++) inR[p] = 1;
    long fail = 0, dead = 0, failnodead = 0, minpad_lt = 0;
    for (long t = 0; t < trials; t++){ draw_mixer(lo);
      if (force && t == 0){ for (int l = 0; l < 16; l++) PI[5 * FL + 16 * 3 + l] = (uint16_t)(200 + 7 * l + (((200 + 7 * l) % FL) == 16 * 3 + l)); }   // word (block 40, l' = 3) dead
      int nd = 0; for (int u = 0; u < 232; u++){ int any = 0; for (int e = 0; e < 16; e++) if (!inR[adj(&LVX[u], e)]) any = 1; nd += !any; }
      int m = saturating(); if (m != NL){ fail++; if (!nd) failnodead++; } if (nd) dead++; (void)minpad_lt; }
    printf("M13 law=%s seed=%ld trials=%ld | left vertices %d (232 mixed words + 112 pad words), right 1792 | no saturating matching: %ld | some dead word (all 16 pads < 1280): %ld | failures without a dead word: %ld\n",
      lo ? "rule P_80 (ideal)" : "stock (ideal)", seed, trials, NL, fail, dead, failnodead);
    printf("M13 working memory: selection table %d bytes, matchR %zu bytes, visit stamps %zu bytes (a device would use a bitmap: 384 bytes); field multiplications: 0\n", 2 * B * FL, sizeof matchR / 1 * 1792 / PADS, sizeof(int) * 1792);
    return 0; }
  // m16
  LOGN = (int)arg_i(argc, argv, "logn", 16); long data = arg_i(argc, argv, "data", 30916); int N = 1 << LOGN; NBLK = N / FL; KBLK = (int)((N - data) / FL); B = NBLK - KBLK;
  int s16[7] = {6,6,6,5,5,5,5}, s17[7] = {6,6,6,6,6,5,5}; const int *s = LOGN == 16 ? s16 : s17; int Q0 = 38, Q1 = 28;
  int nu = Q0 + 2 + s[0] + s[1] + s[2] + s[3], nu7 = nu - s[3]; int allk = !strcmp(arg_s(argc, argv, "kmix", "greedy"), "all"); long nper = arg_i(argc, argv, "per", 200);
  memset(inR, 0, sizeof inR); int nR0 = 0; for (int a = 0; a < nu; a++) for (int l = 0; l < 16; l++) if (l == 0 || l >= 8 || a < nu7){ inR[16 * a + l] = 1; nR0++; }
  PI = malloc(2 * (size_t)B * FL); LVX = malloc(sizeof(LV) * (200 + 8 * (size_t)B)); char *inK = malloc(B);
  long fail = 0, tot = 0, sumk = 0, maxk = 0, nsets = 0, maxL = 0, dead = 0;
  for (long t = 0; t < trials; t++){ int nk; if (allk){ memset(inK, 1, B); nk = B; } else nk = kmix_greedy(Q0, Q1, s, inK);
    sumk += nk; if (nk > maxk) maxk = nk; nsets++; NL = 0;
    for (int i = 0; i < B; i++){ if (inK[i]) for (int lp = 0; lp < 8; lp++){ LV v = {1, 0, i, lp}; LVX[NL++] = v; } }
    int nwords = NL; for (int i = 0; i < B; i++) if (!inK[i]){ LV v = {2, 0, i, 0}; LVX[NL++] = v; }
    for (int a = nu; a < 192; a++){ LV v = {0, a, 0, 0}; LVX[NL++] = v; } if (NL > maxL) maxL = NL;
    for (long r = 0; r < nper; r++){ draw_mixer(lo);
      if (force && r == 0){ int i = LVX[0].i, lp = LVX[0].lp; for (int l = 0; l < 16; l++){ int p = 16 * (3 + l) + 9; if (p % FL == 16 * lp + l) p += 16; PI[i * FL + 16 * lp + l] = (uint16_t)p; } }  // first K_mix word dead (pads in R0; a duplicate within a lane is harmless for the test)
      int nd = 0; for (int u = 0; u < nwords; u++){ int any = 0; for (int e = 0; e < 16; e++) if (!inR[adj(&LVX[u], e)]) any = 1; nd += !any; }
      int m = saturating(); tot++; if (m != NL) fail++; if (nd) dead++; } }
  printf("M16 logn=%d data=%ld (kb=%d, B=%d) law=%s kmix=%s | nu=%d nu7=%d |R0|=%d right=%d | (positions, challenges) sets %ld, |K_mix| mean %.2f max %ld, left vertices max %ld | mixers %ld: no saturating matching %ld, some dead K_mix word %ld\n",
    LOGN, data, KBLK, B, lo ? "rule P_80 (ideal)" : "stock (ideal)", allk ? "all" : "greedy", nu, nu7, nR0, PADS - nR0, nsets, (double)sumk / nsets, maxk, maxL, tot, fail, dead);
  return 0; }
