# r3k-circuits: all pinned circuits at 3,072 pads, and key-switch authorization

Scope: the HYBRID (level-0 Merkle leaf salts removed, level-1 salts kept), tier 1 only: the honest-prover
event E_0 := "some unopened level-0 row has pad-rank excess d_x <= 1", target Pr[E_0] <= 2^-100, with
`PAD_WORDS` raised from 2,048 to 3,072. Nothing in the repository was modified; the prover with 3,072 pads
was run from a scratch copy. Scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/r3k/circuits/`.

Status words: PROVED (complete argument written here), PROVED-MOD X (complete modulo the named hypotheses),
INHERITED (taken from an earlier note, read but not re-derived), COMPUTED (output of a script named here),
MEASURED (exact GF(2^128) rank computation on a transcript of the executing prover), HEURISTIC.

---------------------------------------------------------------------------------------------------
## 0. Verdict

1. **Eight production instantiations**, two opening profiles (section 1). At 3,072 pads **no pinned circuit
   changes N**, so proof bytes are unchanged and the prover does 1,024 more random words (section 2).
   The frame and the key digest do not contain `PAD_WORDS`: frames are byte-identical at 2,048 and 3,072
   (COMPUTED from the real `Policy`), so a 2,048-pad prover and a 3,072-pad verifier are not separated by
   the key digest. That has to be handled by whoever makes the change (pinned digests do not move by
   themselves).
2. **Seven circuits (N = 2^16, 2^17; profile 6-8~14-10)**: every hypothesis of Theorem L0+ in its profile
   form (`hyb-scope.md` 4.3) holds at 3,072 pads; the bound evaluates to between 2^-112.65 and 2^-114.22
   (section 3; COMPUTED with my own implementation of the formula; the transfer of Theorem L0+ to these
   N and fold schedules is INHERITED from `hyb-scope.md`, one author, and is being re-derived by another
   task). Worst constant: IronwoodJoinSplit<5>, 2^-112.649. Tightest in pads: key-switch validity, which
   needs >= 2,944 pads; at 2,816 its counting hypothesis fails by ONE pad (1,777 > 1,776).
3. **Key-switch authorization (3,692 data words, N = 2^13; profile 4-7~12-11)**: Theorem L0+ is not
   applicable (its Lemma 5.1 needs |K_U| >= 130 blocks; there are 53; at 2,048 pads the CONCLUSION of
   Lemma 5.1 is false, MEASURED 6 of 13). I give a separate theorem, **Theorem KS** (section 5,
   PROVED-MOD D_int, H-ind and the inherited row table and identities), which uses neither Lemma 5.1's
   stage 2, nor (B7), nor block slices, nor (K0):

       Pr[E_0] <= 8,487/(2^128 - 1) + (1 + 2^-35) sum_{j=0..9} p_{9-j} Q_j  <  2^-114.94   at 3,072 pads,

   with exact rational matching tails (p_9 <= 2^-127.18). No source change is needed for this circuit at
   3,072 pads and it does not have to keep its level-0 salts. Supported by exact-model rank runs on 6 real
   transcripts and 8 adversarial variants: every equality and inequality of the chain holds (section 6).
4. **Smallest block-aligned pad count with bound <= 2^-100** (section 4): 2,304 / 2,304 / 2,432 / 2,432 /
   2,560 / 2,816 / **2,944** for the seven large circuits; key-switch authorization 2,816 by Theorem KS as
   stated, 2,432 with its E_D refinement. The worst circuit is key-switch validity (2,944). 3,072 is the
   next multiple of 128 after it, and the next multiple of 1,024 after 2,048.
5. Upper limits: payment (first key, 62,280 data words) has 184 words of headroom at 3,072 pads; at
   >= 3,328 pads its N doubles to 2^17. Key-switch authorization doubles to 2^14 above 4,480 pads.

---------------------------------------------------------------------------------------------------
## 1. Every instantiation of the hinoki Policy in the repository

`Policy::new(packed_log, rates, query_work, second_fold_log, data_words, slack_logs)`
(`crates/hinoki/src/pcs/beep/mod.rs`) sets packed_log := max(packed_log, ceil_log2(data_words + PAD_WORDS))
and refuses if view_count() > PAD_WORDS or data_words.div_ceil(final_lanes) > PAD - ceil(PAD/final_lanes);
`Layout::visit` (`compact_mask.rs` l.47-53) refuses if first_block < PAD_WORDS. The only non-test caller is
`opening_policy` in `crates/hinoki/src/proof/keygen.rs`, which parses the ladder
`beep-mask-pallas-compact:a-b~p-q` of an `OpeningProfile` and passes shape.log_packed_len(), the rates,
query_grinding, recursive_k, the committed words and the slacks.

Two production `OpeningProfile` constants exist:

| constant | ladder | recursive_k | query_grinding | row_log | users |
|---|---|---|---|---|---|
| `orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/mod.rs:44` `PROFILE` | 6-8~14-10 | 3 | 18 | Some(16) | IronwoodJoinSplit<N> (recovery and payment keys), OrchardRecovery, SaplingRecovery, key-switch validity |
| `.../recovery/key_switch/authorization.rs:54` `PROFILE` ("the opening profile that the hardware wallet proves with") | 4-7~12-11 | 3 | 13 | Some(14) | key-switch authorization |

Instantiations. "data" = committed data words. N, queries, fold samples, view count and final words are
the output of the real `Policy` (harness mode `x4-policy`, both pad counts, `logs/policy.log`); the data
words were re-read by running the repository's own tests on the scratch copy with a debug print in
`keygen.rs` (`logs/datawords_rerun.log`, all tests passed).

| # | circuit | data | N (2,048 and 3,072 pads) | level-0 / level-1 queries | fold samples | view count | final words | how sure |
|---|---|---|---|---|---|---|---|---|
| 1 | IronwoodJoinSplit<2>, recovery key | 30,916 | 2^16 | 38 / 28 | 6,6,6,5,5,5,5 | 1,410 | 512 | digest fixture `circuit_description_ironwood_recovery`; fixture assertion `RECOVERY_PACKED_WORDS = 2^23/128 = 65,536 = key.packed_words()`; data words printed by the pinned test |
| 2 | OrchardRecovery | 34,525 | 2^16 | 38 / 28 | 6,6,6,5,5,5,5 | 1,410 | 512 | constant profile; data words printed by a passing test; no digest fixture found |
| 3 | SaplingRecovery | 51,931 | 2^16 | 38 / 28 | same | 1,410 | 512 | as 2 |
| 4 | payment, first key (JoinSplit<2>) | 62,280 | 2^16 | 38 / 28 | same | 1,410 | 512 | digest fixture `circuit_description_ironwood_payment`; data words printed by `keys_match_the_pinned_digests` |
| 5 | IronwoodJoinSplit<5>, recovery key | 69,332 | 2^17 | 38 / 28 | 6,6,6,6,6,5,5 | 1,926 | 1,024 | fixture `..._recovery_5`; data words printed by a passing test |
| 6 | payment, second key (JoinSplit<5>) | 100,656 | 2^17 | 38 / 28 | same | 1,926 | 1,024 | fixture `..._payment_5`; printed by the pinned test |
| 7 | key-switch validity | 114,581 | 2^17 | 38 / 28 | same | 1,926 | 1,024 | fixture `..._key_switch_validity`; printed by the pinned test |
| 8 | key-switch authorization | 3,692 | 2^13 | 58 / 33 | 5,5,5,5,5,5,5 | 1,311 | 64 | fixture `..._key_switch_authorization` (+ device key/frames/proof fixtures); printed by the pinned test |

All: 16 level-0 lanes, 8 level-1 lanes, 128 final lanes, 2 header pins, 2 level-1 pins. Trees:
2^16: 262,144 / 131,072 rows; 2^17: 524,288 / 262,144; 2^13: 8,192 / 8,192. Frames (identical at both pad
counts): 2^16 `[d0,12,04,76,03,38]`, 2^17 `[d1,12,04,76,03,38]`, 2^13 `[cd,0d,04,54,03,47]`.

Not production (test or bench only; listed for completeness): `halo2_gadgets/src/utilities/hinoki/
{edwards,foreign_field,blake2b_binary}.rs` (inside `#[cfg(test)]`), `halo2_gadgets/benches/bonsai_blake2b.rs`,
orchard `testing.rs:260` (unslacked 6-8), `key_switch/authorization/tests.rs:116` (query_grinding 14: same
layout, frame byte 0e), hinoki `proof/tests/*`, and the unit tests of `pcs/beep/mod.rs`
(`Policy::new(16,[6,7],18,4,33_427,None)`, `(15,[6,8],18,3,30_000,None)`, `(15,[6,8],18,3,30_100,Some([14,10]))`).
The stand-in of the earlier notes (30,100 words, N = 2^15) is the last of these; at 3,072 pads it moves
to N = 2^16 (30,100 + 3,072 > 32,768). `docs/piop.md:567` still says 2^15 packed words (stale).

Not established by me: that no other crate outside this workspace instantiates the Policy.

---------------------------------------------------------------------------------------------------
## 2. Layout at 3,072 pads

COMPUTED by the real `Policy`/`Layout` built with `PAD_WORDS = 3072` (`logs/policy.log`):

| # | circuit | N | first_block | zero words (2,048 -> 3,072) | mixed blocks | headroom data + 3,072 vs N |
|---|---|---|---|---|---|---|
| 1 | JoinSplit<2> recovery | 2^16 | 34,560 | 32,512 -> 31,488 | 242 | 31,548 |
| 2 | OrchardRecovery | 2^16 | 30,976 | 28,928 -> 27,904 | 270 | 27,939 |
| 3 | SaplingRecovery | 2^16 | 13,568 | 11,520 -> 10,496 | 406 | 10,533 |
| 4 | payment, first key | 2^16 | 3,200 | 1,152 -> **128** | 487 | **184** |
| 5 | JoinSplit<5> recovery | 2^17 | 61,696 | 59,648 -> 58,624 | 542 | 58,668 |
| 6 | payment, second key | 2^17 | 30,336 | 28,288 -> 27,264 | 787 | 27,344 |
| 7 | key-switch validity | 2^17 | 16,384 | 14,336 -> 13,312 | 896 | 13,419 |
| 8 | key-switch authorization | 2^13 | 4,480 | 2,432 -> 1,408 | 29 | 1,428 |

* **N does not change for any circuit.** Queries, fold samples, view count, final words and frame are
  functions of (N, rates, query work, slacks) and are unchanged. Hence the **proof-size delta of the
  larger pad region is 0 bytes**: pads are committed message words, they are never sent (argued from the
  code and the unchanged Policy outputs; I did not measure serialized proofs).
* Prover cost delta (argued from `compact_mask.rs`, not timed by me): 1,024 more random field elements
  (16 KiB of randomness) in `mask`; the per-lane list `available` has 3,048 instead of 2,032 entries (128
  rebuilds per call of `visit`); the number of mixer draws (128 per mixed block) is unchanged; no FFT, no
  Merkle and no fold size changes.
* Policy checks at 3,072: view_count <= PAD (1,926 <= 3,072); data_words.div_ceil(128) <= PAD - ceil(PAD/128)
  = 3,048 (largest: 896); first_block >= PAD for all eight (smallest: 3,200 for payment first key).
* Payment, first key, is the binding one: 62,280 + 3,072 = 65,352 <= 65,536. At PAD >= 3,328 (block
  aligned) its N becomes 2^17: final words 512 -> 1,024 (+8,192 bytes), one more sibling per opened path
  in both trees, and roughly twice the commitment work. So 3,072 and 3,200 are the only block-aligned
  values above 2,944 that keep all eight N.
* `PAD_WORDS` is not in the frame nor (through the frame) in the key digest.

---------------------------------------------------------------------------------------------------
## 3. The seven circuits of profile 6-8~14-10 at 3,072 pads (Theorem L0+, profile form)

INHERITED statement (`t100-lvl0.md` Theorem L0+, generalised in `hyb-scope.md` 4.3). With f_0..f_6 the fold
samples, q0, q1 the query counts, P the pads:

    nu  = 2 + f_0 + f_1 + f_2 + f_3 + q0        (slice vectors),   A0 = nu + 1 words,   reserve R = 16 A0
    del = (2 + f_0 + .. + f_3) + 2 + (f_4 + f_5 + f_6) + q0 + q1   (block slices),   K' = first del blocks of K_U
    (P1) f_0, .., f_3 >= 2 and f_4 >= 3          (chosen sources exist)
    (P2) R <= P
    (P3) |K_U| >= del                            (K' exists; Lemma 5.1)
    (P4) NP + 8 NK + (NMB - NK) <= P - R         (counting; NP = P/16 - A0 pad words outside the reserve,
                                                  NMB mixed blocks, NK = min(del, NMB))
    Pr[E_0] <= c_P/(2^128 - 1) + (1 + 2^-35) ( p_14 + sum_{j>=1} p_{14-j} Q_j + Pr[E_D] p_11 + sum_{j>=1} p_{11-j} Q_j ),
    c_P = deg(A) + deg(B7) + 39 + 15 + 18 + 14 + 2,
    deg(A) = (nu - 1)(32 + 8 f_0 + 4 f_1 + 2 f_2 + f_3),   deg(B7) = 60 kmax   (kmax = largest block index of K').

p_t is the union bound over minimal Hall violators of the matching graph (i pad words, j word vertices,
h block vertices). My implementation: `mb.py` (written from the statement, not importing the earlier
`mbp.py`), self-test against the published stand-in tails `logs/mb_selftest.log` (2,048 pads: log2 p_14 =
-117.7789 against the certificate's -117.7784; five further values equal to 4 decimals). `scan.py`
evaluates the formula, bounding the two sums by 2 Q_1 p_10 + 4 Q_2. The mixer's modulo bias is at most
(1 + 3,048/2^64)^(128 * 896) < 1 + 2^-35.6.

COMPUTED at P = 3,072 (`logs/scan_2048_4096_s128.log`):

| # | circuit | nu | reserve | spendable | (P4) left | del / \|K_U\| | kmax | c_P | log2 p_11 | log2 p_14 | log2 Pr[E_D] | log2 Q_1 | bound |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | JoinSplit<2> recovery | 63 | 1,024 | 2,048 | 1,126 | 108 / 266 | 353 | 28,770 | -184.12 | -238.57 | -98.84 | -99.48 | 2^-113.188 |
| 2 | OrchardRecovery | 63 | 1,024 | 2,048 | 1,154 | 108 / 294 | 325 | 27,090 | -182.38 | -236.35 | -98.84 | -99.48 | 2^-113.275 |
| 3 | SaplingRecovery | 63 | 1,024 | 2,048 | 1,290 | 108 / 430 | 189 | 18,930 | -175.89 | -228.08 | -98.84 | -99.48 | 2^-113.792 |
| 4 | payment, first key | 63 | 1,024 | 2,048 | 1,371 | 108 / 511 | 108 | 14,070 | -172.99 | -224.40 | -98.84 | -99.48 | 2^-114.220 |
| 5 | JoinSplit<5> recovery | 64 | 1,040 | 2,032 | 1,439 | 110 / 566 | 567 | 41,794 | -167.31 | -217.17 | -97.82 | -98.05 | **2^-112.649** |
| 6 | payment, second key | 64 | 1,040 | 2,032 | 1,684 | 110 / 811 | 322 | 27,094 | -161.37 | -209.62 | -97.82 | -98.05 | 2^-113.274 |
| 7 | key-switch validity | 64 | 1,040 | 2,032 | 1,793 | 110 / 920 | 213 | 20,554 | -159.30 | -206.99 | -97.82 | -98.05 | 2^-113.673 |

Per hypothesis: (P1) holds (samples 6,6,6,5,5 resp. 6,6,6,6,6); (P2) 1,024 resp. 1,040 <= 3,072; (P3) holds
with a wide margin; (P4) holds, tightest for key-switch validity (1,793 <= 2,032, slack 239 pads).
(K0) is not a hypothesis of Theorem L0+. Every bound is the challenge term c_P/2^128 to three decimals:
the matching part is below 2^-200. Pr[E_D] and Q_1 are above 2^-100 at these N but enter only in products
with p_11, p_10.

What is and is not established here. Established (COMPUTED): the layout, the parameters and the value of
the formula. NOT re-derived by me: that Theorem L0+ and its lemmas transfer to N = 2^16, 2^17 with these
fold schedules (the row/lane tables for 6 samples in folds 2..4, the degree counts in c_P, the constant
14 + 2 for (N), G_5, g'). That is the profile form of `hyb-scope.md`, one author; a separate task
re-derives it. The tails are float64 evaluations with a 10^-6 relative margin, not interval certificates.

---------------------------------------------------------------------------------------------------
## 4. Smallest pad count per circuit (scan 2,048..4,096 step 128; 4,608..8,192 step 512)

COMPUTED (`logs/scan_2048_4096_s128.log`, `logs/scan_4608_8192_s512.log`, `logs/ksbound.log`). "fails"
names the first hypothesis that fails just below the threshold.

| # | circuit | smallest P with bound <= 2^-100 | bound there | below it |
|---|---|---|---|---|
| 1 | JoinSplit<2> recovery | 2,304 | 2^-113.17 | 2,048: (P4) 1,062 > 1,024; 2,176: (P4) holds, tail trivial |
| 2 | OrchardRecovery | 2,304 | 2^-113.26 | 2,048: (P4) 1,090 > 1,024; 2,176: tail trivial |
| 3 | SaplingRecovery | 2,432 | 2^-113.77 | 2,176: (P4) 1,234 > 1,152; 2,304: tail trivial |
| 4 | payment, first key | 2,432 | 2^-114.19 | 2,304: (P4) 1,323 > 1,280 |
| 5 | JoinSplit<5> recovery | 2,560 | 2^-112.64 | 2,432: (P4) 1,399 > 1,392 |
| 6 | payment, second key | 2,816 | 2^-113.27 | 2,688: (P4) 1,660 > 1,648 |
| 7 | key-switch validity | **2,944** | 2^-113.67 | 2,816: (P4) 1,777 > 1,776 (one pad) |
| 8 | key-switch authorization | 2,816 (Theorem KS); 2,432 (with the E_D refinement, 5.6) | 2^-108.92; 2^-107.91 | 2,688: p_9 = 2^-99.08; 2,304: p_12 = 2^-91.5 |

* **Worst circuit: key-switch validity, 2,944.** Its requirement is the counting hypothesis (P4), which is a
  hypothesis of the PROOF (it needs 8 matched coordinates per block of K_mix and one per other mixed
  block); I do not claim E_0 has large probability at 2,816.
* With the 2,048 pads of today NONE of the eight circuits has a bound: circuits 1..7 fail (P4) (this is the
  "counting obstruction" of `hyb-scope.md`), circuit 8 has only 2^-28.96 (Theorem KS) and its level-1
  rows have rank excess 0 (MEASURED, 1 transcript, `logs/ks13_p2048_dump.rust.log`).
* Upward (step 512 to 8,192): circuits 1..7 stay between 2^-112.56 and 2^-113.99 at every scanned pad
  count; the bounds do not improve above about 2,944 because they are the challenge term c_P/2^128.
  Payment first key moves to N = 2^17 at >= 3,328 pads (2^-112.54 there, larger proof). Key-switch
  authorization moves to N = 2^14 above 4,480 pads; there Theorem L0+ still fails (P3) (|K_U| = 65..93 < del)
  and Theorem KS as stated (N = 2^13) does not apply: I have NO bound for it above 4,480 pads (the KS
  argument would have to be recomputed for the 2^14 ladder; not done).

---------------------------------------------------------------------------------------------------
## 5. Key-switch authorization: why Lemma 5.1 fails, and Theorem KS

Parameters (COMPUTED by the real Policy at 3,072 pads; MEASURED header of every transcript):
N = 2^13 = 8,192 words, 3,692 data words, start = 4,500, first_block = 4,480, zero words [3,072, 4,480),
mixed region [4,480, 8,192) = 29 blocks = 232 words = 3,712 positions; U = [0,3,072) u [4,480,8,192),
|U| = 6,784, 424 words, 53 blocks. Level 0: 16 lanes, 8,192 rows, 58 queries. Level 1: 8 lanes, 8,192 rows,
33 queries. Fold samples 5 in each of the 7 folds; 2 header pins; 2 level-1 pins; 64 final words.
View rows: 1,330 non-coefficient rows + 14 coefficient rows = 1,344 (view count 1,311 after the claim
relations, <= 3,072).

Message index j = 128 k + 16 l' + l (block k, level-1 lane l', level-0 lane l), word a = 8 k + l'.
eps_g := (1 + x_g, x_g) for the fold challenge x_g; e0 := eps_0 (x) eps_1 (x) eps_2 (x) eps_3 in F^16.
G(s) := the mixer map from the pad vector to the U-part of the message (`extend_weights` transposed);
for a functional phi of the message, phi G has pad-coordinates
(phi G)[j] = phi[j] + sum_{pi(pos) = j} s(pos) phi[pos]. V := span of the 1,344 view rows; L := span of the 16
lane functionals of an unopened level-0 row x; d_x := rank((V + L) G) - rank(V G).

### 5.1 Why Lemma 5.1 of `t100-lvl0.md` fails here

Lemma 5.1 proves "the 13 functionals O_s are independent modulo span(nc) on U" in two stages. Stage 1
(lanes of level 0, slices over words) settles the 6 sources of levels 0, 1, 2. Stage 2 settles the 7
sources of levels 3, 4, 5 by restricting an identity between functionals of m_4 to K' := the first del
blocks of K_U and reducing modulo the positional block slices; it needs (B7): 7 challenge block slices
independent modulo (positional block slices + the other challenge block slices) on K'.

Here del = 22 + 2 + 15 + 58 + 33 = 130, and N = 2^13 has 64 blocks in all; |K_U| = 45 at 2,048 pads, 53 at
3,072, at most 64 (at 4,480). The 91 positional block slices alone are more than |K_U| vectors of F^{K_U}:
modulo them nothing is left, (B7) cannot hold, and no choice of K' repairs it. This is hypothesis (P3).

It is not only the proof that fails. HEURISTIC dimension count: the functionals of m_4 on U live in
F^8 (x) F^{K_U}; the view contains e1 (x) (anything) (the 64 final words) and F^8 (x) (33 level-1 positional
block slices) (all 8 lanes of each opened level-1 row). In the quotient, of dimension 7 (|K_U| - 33), the
remaining type-1 directions of span(nc) are 30 DEEP rows of folds 4..6, 2 level-1 pins, and e0 (x) v for the
80 slice vectors v (58 opened rows and 22 challenge vectors): 112 directions, and the 7 sources of
levels 3..5 need 7 more. At 2,048 pads the quotient has dimension 7 * 12 = 84 < 112: span(nc) fills it and
all 7 sources are absorbed. MEASURED at 2,048 pads (my run, `logs/ks2048_t0_mx.log`): O modulo nc = 6 of 13,
a - rank(nc G) = 7, every unopened level-0 row d_x = 15, every level-1 row rank excess 0. At 3,072 pads the
quotient has dimension 7 * 20 = 140 >= 119 and MEASURED O modulo nc = 13 of 13, d_x = 16 for all 8,134
unopened rows of 6 transcripts (`logs/ks13_p3072_dump.rust.log`), level 1: 7. The count says the conclusion
of Lemma 5.1 becomes generically true from 2,688 pads on, but its PROOF needs 130 blocks and is
unavailable at every pad count for which N stays 2^13.

Also not transferable in the other direction: the argument below needs about P * 15/16 >= 16 A0 + 8 NMB
spendable pads for ALL mixed words; for the large circuits (NMB = 242..896 blocks = 1,936..7,168 words)
that is out of reach at 3,072 pads. The two arguments are complementary.

### 5.2 Rows (INHERITED from `k0.md` sections 1, 4.1, 4.3; MEASURED here entrywise through the model)

Slice vectors over words a (nu = 80 when the 58 positions are distinct; fewer otherwise):

| point | number | slice vector v(a) | lane space Lambda of the view rows | lane vector mu_s of O_s (chosen source) |
|---|---|---|---|---|
| header z | 2 | X_a(z^16) | F (1,z)(x)(1,z^2)(x)(1,z^4)(x)(1,z^8) | (0,1)(x)(1,z^2)(x)(1,z^4)(x)(1,z^8), level 0 (both) |
| fold-0 z | 5 | X_a(z^8) | F^2 (x)(1,z)(x)(1,z^2)(x)(1,z^4) | eps_0 (x)(0,1)(x)(1,z^2)(x)(1,z^4), level 1 (first two points) |
| fold-1 z | 5 | X_{4a}(z) | eps_0 (x) F^2 (x)(1,X_1)(x)(1,X_2) | eps_0 (x) eps_1 (x)(0,1)(x)(1,X_2), level 2 (first two points) |
| fold-2 z | 5 | X_{2a}(z) | eps_0 (x) eps_1 (x) F^2 (x)(1,X_1) | (level 3: not used below) |
| fold-3 z | 5 | X_a(z) | eps_0 (x) eps_1 (x) eps_2 (x) F^2 (contains e0) | none |
| opened row p | <= 58 | X_a(alpha_p) | F^16 | none |

(X_n the novel basis, deg X_n = n, X_n = prod over the bits of n; X_1, X_2 evaluated at the point of the row.)

* nc0 := the view rows of fold index < 4: 2 header pins, 2 * 5 DEEP rows for each of the folds 0..3, the 16
  lanes of each opened level-0 row (970 rows for 58 distinct positions). Each is (lane vector in Lambda) (x)
  (its slice vector) as a functional of the message.
* Every other non-coefficient row (DEEP rows of folds 4..6, level-1 pins, lanes of opened level-1 rows,
  final words: 360 rows) and the coefficient rows c0_f, c1_f of the folds f = 4, 5, 6 are functionals of
  m_4, i.e. of the form e0 (x) g with g a functional over words. PROVED from the code path: a row of fold
  index f is eps_0 (x) .. (x) eps_{f-1} (x) w (`addrow` of the model = the fold recursion of `mod.rs`), for
  ANY weight w, in particular for the actual weights that carry gamma_0 ext_s(q).
* O_s := <odd m_f, even u_s^(f)> at f = lvl(s); for lvl(s) <= 2 it equals mu_s (x) v_{i(s)} with the lane
  vector of the table (INHERITED).
* Coefficient rows (INHERITED, the display before Proposition C of `t100-lvl0.md`): for f = 0, 1, 2 with
  s, s' the two chosen sources of level f, K_f := [[z_s, z_s'], [(1+z_s)^2, (1+z_s')^2]],
  det K_f = (z_s + z_s')(1 + z_s z_s'), and modulo span(nc0):

      K_f^-1 (c0_f, c1_f)^T = (terms free of d_s, d_s') + (d_s O_s, d_s' O_s')^T,

  where d_s is the batching scalar of source s and the free terms depend only on scalars drawn earlier,
  on the scalars of non-chosen sources, on gamma_0, q, the scales and the points.

### 5.3 The space B and the chain

B := { e0 (x) g : g a functional over the words of U } (dimension 424 on U). U is a union of whole words,
so the restriction to U of every row of the second bullet above lies in B restricted to U.
S_2 := the 6 chosen sources of levels 0, 1, 2. T' := nc0 + B + span{O_s : s in S_2}, T'' := T' + L. All of
nc0, B, O_s, L are free of the scales and of the batching scalars.

Conditions (all free of x):
* (N4): x_0, x_1, x_2, x_3 not in {0, 1}  (every entry of e0 is nonzero).
* (A): the slice vectors are linearly independent on the words a < 80.
* (C2): for the 6 sources of S_2 with point z: level 0: x_1 != (1+x_1) z^2; level 1: x_2 != (1+x_2) z^2;
  level 2: x_3 != (1+x_3) X_2(z).
* (D2'): det K_f != 0 for f = 0, 1, 2.

A0 := the words [0, 81) (pads [0, 1,296), "the reserve"; 1,296 <= P is needed). E_D(x) := "the slice vectors
together with ev_x = (X_a(alpha_x))_a are dependent on A0".

**Step 1 (monotonicity; PROVED).** d_x >= rank((V + B + L) G) - rank((V + B) G).
Proof. For subspaces X, Z, L of a vector space, dim((X + L)/X) >= dim((X + Z + L)/(X + Z)) (the natural map
(X + L)/X -> (X + Z + L)/(X + Z) is onto). Apply to the row spaces VG, BG, LG. QED

**Step 2 (upper bound; PROVED, every challenge value, all scales, every q and gamma_0).**
rank((V + B) G) <= rank_U(nc0 + B) + 8.
Proof. phi G depends only on phi restricted to U, and rank(XG) <= rank_U(X). By 5.2, V + B = nc0 + B +
span{c0_f, c1_f : f = 0..3} on U. QED

**Step 3 (Lemma KS-1: the six sources; PROVED-MOD the row table).** Under (A), (C2):
rank_U(T') = rank_U(nc0 + B) + 6.
Proof. Let sum_{s in S_2} c_s O_s + nu + e0 (x) g = 0 on U, nu in span(nc0). Restrict to the words a < 80
(pad words) and group by slice vector: sum_p lam_p (x) ev_p + sum_i tau_i (x) v_i + e0 (x) g = 0, where
lam_p in F^16, tau_i = lam_i + c_s mu_s with lam_i in Lambda_i, the term c_s mu_s being present exactly when
the point i carries a source of S_2. By (A) the slice vectors restricted to a < 80 are independent; extend
them to a basis of F^80 and expand g: comparing coefficients, tau_i = t_i e0 for scalars t_i (and the
coefficients on the added basis vectors vanish because e0 != 0).
- level 0: tau_i = (lam (1,z) + c_s (0,1)) (x) (1,z^2)(x)(1,z^4)(x)(1,z^8). If t_i != 0, two nonzero pure
  tensors are equal, so eps_1 is proportional to (1,z^2), i.e. x_1 = (1+x_1) z^2: excluded by (C2). So
  t_i = 0, lam (1,z) + c_s (0,1) = 0, c_s = 0.
- level 1: tau_i = (y (x) (1,z) + c_s eps_0 (x) (0,1)) (x) (1,z^2)(x)(1,z^4), y in F^2. t_i != 0 forces eps_2
  proportional to (1,z^2): excluded. So y (x) (1,z) = c_s eps_0 (x) (0,1), and (1,z), (0,1) are not
  proportional: c_s = 0.
- level 2: tau_i = eps_0 (x) (y (x) (1,X_1) + c_s eps_1 (x) (0,1)) (x) (1,X_2). t_i != 0 forces eps_3
  proportional to (1,X_2(z)): excluded. So c_s = 0 as before. QED
(This is stage 1 of Proposition 4.3 of `k0.md` with B added to the space; adding B costs nothing because
stage 1 already allows an arbitrary e0 (x) G term. Stage 2 is not needed: the sources of levels 3, 4, 5 are
given up, which is why Step 2 has + 8 and not + 2.)

**Step 4 (Theorem F': fold-through; PROVED-MOD the row table).** Let Sigma* be a set of coordinates of U
that contains all 16 lanes of every word of A0 and at least one coordinate of every other word of U. Under
(N4), (A): restriction to Sigma* is injective on T' restricted to U, i.e.
rank(T' restricted to Sigma*) = rank_U(T').
Proof. Let tau in T' vanish on Sigma*. On U, tau = sum_i lam_i (x) v_i + e0 (x) g (sum over all slice
vectors, lam_i in F^16). Let eta: F^16 -> F^15, eta(mu)_l := e0[0] mu_l + e0[l] mu_0 (l = 1..15); by (N4),
ker eta = F e0. Applying eta lane-wise removes e0 (x) g. All 16 lanes of the words of A0 are in Sigma*, so
sum_i eta(lam_i) (x) v_i = 0 on A0, and by (A) (A0 contains the words a < 80) eta(lam_i) = 0 for every i,
i.e. lam_i = c_i e0. Hence tau = e0 (x) g' on U with g' := g + sum_i c_i v_i. For every word a of U there is a
lane l_a with (a, l_a) in Sigma*, and 0 = tau(a, l_a) = e0[l_a] g'(a) with e0[l_a] != 0 by (N4). So g' = 0 on the
words of U and tau = 0 on U. QED

**Step 5 (lane lemma; PROVED-MOD the row table).** Under (N4), (A), for an unopened level-0 row x let
Lam_x := {lambda in F^16 : (sum_l lambda_l lane_l(x)) restricted to Sigma* lies in T' restricted to Sigma*}.
Then dim Lam_x = 1 outside E_D(x), and dim Lam_x <= 4 always. Consequently
rank(T'' restricted to Sigma*) = rank_U(T') + 16 - dim Lam_x.
Proof. e0 (x) ev_x is in B, so e0 is in Lam_x. Let sum_l lambda_l lane_l(x) - tau vanish on Sigma*, tau in T';
as in Step 4, on A0: eta(lambda) (x) ev_x = sum_i eta(lam_i) (x) v_i with lam_i in Lambda_i^T := the span of the
lane vectors multiplying v_i in the generators of T'. (i) Outside E_D(x), ev_x is not in the span of the
v_i on A0, so eta(lambda) = 0 and lambda is in F e0. (ii) Otherwise ev_x = sum_i c_i v_i on A0 with unique c
(by (A)), and c_i eta(lambda) = eta(lam_i) for all i. Some i with c_i != 0 is a challenge index: the
evaluation vectors ev_x, ev_p at <= 59 pairwise distinct points are independent on a prefix of 81 words
(deg X_a = a). For that i, lambda is in Lambda_i^T + F e0, and dim Lambda_i^T <= 2 (header: 1 view row + the
source), 3 (fold 0, fold 1: 2 + the source), 2 (fold 2, fold 3; fold 3 contains e0). So dim Lam_x <= 4.
The rank formula follows from Step 4. QED
(Case (ii) is real: forcing a fold-0 point with z^8 = alpha_x gives dim Lam_x = 4 or 3 and d_x = 14,
MEASURED, section 6.)

**Step 6 (matching; PROVED).** Bipartite graph M(pi): left vertices = the P/16 - 81 pad words outside A0
(111 at 3,072 pads) and ALL 232 mixed words; right vertices = the P - 1,296 pads outside the reserve
(1,776); a pad word is joined to its own 16 pads, a mixed word to the pads pi(pos) >= 1,296 of its 16
positions. t(pi) := (number of left vertices) - (size of a maximum matching). Given a maximum matching let
Sigma* := all coordinates of the words of A0, the matched coordinate of every matched word (for a pad word
the matched pad itself, for a mixed word a position mapped to the matched pad), and any one coordinate of
each unmatched word; Sigma := Sigma* minus the t(pi) coordinates of the unmatched words. Sigma is a partial
transversal of the pad clusters {j} u pi^-1(j): the coordinates in A0 are the pads j < 1,296 themselves, the
others lie in pairwise distinct clusters j >= 1,296. And rank(T'' on Sigma) >= rank(T'' on Sigma*) - t(pi).
The graph is ONE graph, a function of pi only: no union over block sets K_mix, no block vertices.

**Step 7 (scales; INHERITED Theorem R+, proof in `t100-lvl0.md` 3.2, read and found complete).** T'' is
free of the scales. For fixed (pi, positions, points, fold challenges), with the scales independent and
uniform on F \ {0}: delta_s(x) := rank(T'' on Sigma) - rank(T'' G(s)) (positive part) satisfies
Pr[delta_s(x) >= d] <= C(k, d) rho^d, rho = 1/(2^128 - 1), k = rank(T'' on Sigma) <= 970 + 424 + 6 + 16 = 1,416.

**Step 8 (batching scalars; PROVED-MOD H-ind and the coefficient-row display of 5.2).** Under (D2'): fix
everything except the 6 scalars d_s, s in S_2. Then
rank((V + B + L) G) >= rank(T'' G) - delta_d(x),   Pr[delta_d(x) >= d] <= C(6, d) 2^(-128 d).
Proof. R := the row space of (nc0 + B + L) G. Choose a maximal subset I of S_2 with the O_s G, s in I,
independent modulo R; |I| = rank(T'' G) - rank(R). Order S_2 by level. By the display of 5.2 (K_f invertible
by (D2'); span(nc0) G lies in R), the row space of {c0_f, c1_f : f <= 2} G contains, modulo R, the rows
r_s = w_s + d_s O_s G, s in I, where w_s depends on the d of lower levels and on fixed quantities only. The
d_s are independent and uniform on F (H-ind). Lemma T (`t100-lvl0.md` 3.3) gives
rank({c0_f, c1_f : f <= 2} G modulo R) >= |I| - delta_d with the stated tail, and (V + B + L) G contains R and
these coefficient rows. QED

**Theorem KS (PROVED-MOD D_int, H-ind, the row table and the coefficient-row display of 5.2).** For the
key-switch authorization policy (N = 2^13, 3,692 data words, fold samples 5^7, 58 / 33 queries) with P pads,
2,048 <= P <= 4,480, P a multiple of 128 (the range in which the real layout was computed; N = 2^13,
reserve 1,296 <= P, view count 1,311 <= P):

(a) For every position set, every pi, all scales, every q and gamma_0, and all challenge values satisfying
    (N4), (A), (C2), (D2'), every unopened level-0 row x has

        d_x >= 14 - dim Lam_x - t(pi) - delta_s(x) - delta_d(x)  >=  10 - t(pi) - delta_s(x) - delta_d(x),

    and d_x >= 13 - t(pi) - delta_s(x) - delta_d(x) outside E_D(x).
(b) Pr[delta_s(x) + delta_d(x) >= j | pi] <= C(1,422, j) rho^j for every row x.
(c) Pr[E_0] <= c_K/(2^128 - 1) + (1 + 2^-35) sum_{j=0..9} p_{9-j} Q_j,
    c_K = 7 + 8,453 + 18 + 9 = 8,487,   Q_0 = 1, Q_j = min(1, 8,192 C(1,422, j) rho^j),   p_0 = 1,
    p_t >= Pr[t(pi) >= t] for the uniform mixer.

Proof. (a) Steps 1..8:
    rank((V+B+L) G) >= rank(T'' G) - delta_d >= rank(T'' on Sigma) - delta_s - delta_d
                    >= rank(T'' on Sigma*) - t - delta_s - delta_d
                    =  rank_U(nc0 + B) + 6 + 16 - dim Lam_x - t - delta_s - delta_d,
    rank((V+B) G)   <= rank_U(nc0 + B) + 8;  subtract and use Step 1.
(b) delta_s is a function of the scales given (pi, positions, points, fold challenges), and T'' does not
involve the batching scalars; the tail of delta_d holds given everything but the 6 scalars, in particular
given the scales. So Pr[delta_s >= a, delta_d >= b] <= C(1,416, a) rho^a C(6, b) rho^b, and the sum over
a + b = j is C(1,422, j) rho^j (Vandermonde; 2^-128 < rho).
(c) Challenge conditions, each a nonzero polynomial for every position set, Schwartz-Zippel under H-ind:
(N4) x_0 is uniform on F \ {0} (1 value), x_1, x_2, x_3 two values each: 7. (A): the <= 58 positional
vectors are independent on a prefix (distinct points); add the 22 challenge vectors one at a time with
Lemma 4.4 of `k0.md` (entries X_{2^c a}(z^e), a < 80, pairwise distinct degrees; the span so far has
dimension <= 79 < 80): the 80 x 80 determinant has degree <= 79 (2*16 + 5*8 + 5*4 + 5*2 + 5) = 79 * 107 = 8,453.
(C2): 6 conditions of degree <= 3: 18. (D2'): 3 conditions of degree 3: 9. Outside these, d_x <= 1 forces
t + delta_s + delta_d >= 9; with j := min(delta_s + delta_d, 9): "t >= 9 - j and some row has delta >= j",
and t is a function of pi while Q_j bounds the second event given pi (union over at most 8,192 rows).
The factor 1 + 2^-35 covers the modulo bias of `u64 % remaining` (here at most (1 + 3,048/2^64)^3,712
< 1 + 2^-40). QED

Independence used: pi independent of positions and challenges (D_int) for p_t; scales independent of the
rest and uniform on F \ {0} (D_int) for delta_s; the 6 scalars uniform and independent given the rest
(H-ind) for delta_d; points and fold challenges uniform given the positions (H-ind) for c_K. Honest
prover, one proof. No union over position sets. NOT used: (K0), (B7), block slices, Lemma 5.1 stage 2,
(D3), g', G_5, the sources of levels 3..5, any bound on Pr[E_D].

### 5.4 The matching tail (PROVED bound, EXACT rational evaluation)

If t(pi) >= t there are a set S of left vertices and a set Tset of right vertices with N(S) in Tset,
|Tset| = |S| - t <= 1,776 (shrink S until |S| - t = |N(S)| at the start). With i pad words and j mixed words
in S: Tset contains the 16 i private pads of the pad words, and every one of the 16 j positions of the mixed
words is mapped into reserve u Tset. A final lane holds at most 29 of these positions; within a lane the
mixer is a uniform injection into the ALLOWED = P - P/128 pads of other residue, lanes independent; at most
RES + |Tset| allowed pads lie in reserve u Tset, RES = 1,296 - floor(1,296/128) = 1,286; and
z(z-1)..(z-n+1) / (A(A-1)..(A-n+1)) <= (z/A)^n. Hence

    p_t := sum_{i, j : j >= 15 i + t, i + j - t <= P - 1,296} C(NP, i) C(232, j) C(P - 1,296 - 16 i, i + j - t - 16 i)
              * min(1, ((1,286 + i + j - t)/ALLOWED)^(16 j)).

`ksa_match.py` evaluates this with Python Fractions (no floating point until the final log2).
3,072 pads (`logs/ksa_match_3072.log`): log2 p_t <= -11.77, -24.93, -38.63, -52.74, -67.17, -81.86, -96.78,
-111.90, **-127.18**, -142.63, -158.22, -173.94, -189.78, -205.74 for t = 1..14. The dominant term is always
(i, j) = (0, t): t mixed words with all 16 pads in the reserve.

### 5.5 Numbers at 3,072 pads

c_K/(2^128 - 1) = 2^-114.949; Q_1 = 8,192 * 1,422 rho = 2^-104.53; Q_2 = 2^-223.05;
sum_{j=0..9} p_{9-j} Q_j <= 2^-127.18 + 2^-111.90 * 2^-104.53 + .. < 2^-127.17.

    **Pr[E_0] <= 2^-114.949 + 2^-127.17 < 2^-114.94   (key-switch authorization, 3,072 pads).**

### 5.6 Refinement with E_D (only needed below 2,816 pads)

Outside E_D(x), d_x <= 1 needs t + delta >= 12; on E_D(x) it needs t + delta >= 9. So also
Pr[E_0] <= c_K rho + bias ( sum_{j=0..12} p_{12-j} Q_j + Pr[E_D] p_9 + sum_{j=1..9} p_{9-j} Q_j ), E_D := "E_D(x)
for some unopened x", a challenge event independent of pi (D_int). Pr[E_D] <= (8,192 * 2,400 + 12 * 8,192 +
66)/2^128 = 2^-103.76: if the 12 untwisted challenge values (z^16, z^8 for header and fold 0; z for fold 3)
are pairwise distinct and distinct from all 8,192 row points, the untwisted vectors with ev_x are
independent on A0 and the 81 x 81 determinant is a nonzero polynomial of degree <= 5 * 4 * 80 + 5 * 2 * 80 =
2,400 in the 10 twisted points (fold 1, fold 2), by Lemma 4.4 again. This gives 2^-107.91 at 2,432 pads
(`logs/ksbound.log`); at 3,072 it changes nothing.

### 5.7 Alternatives, for the record

* Without the six sources (T' = nc0 + B only, Steps 1, 2, 4..7; no Step 3, no Step 8, no (C2), no (D2')):
  d_x >= 8 - dim Lam_x - t - delta_s, i.e. >= 7 - t - delta_s outside E_D(x). The bound is then dominated by
  p_6 = 2^-81.86 at 3,072 pads: insufficient. It passes 2^-100 at 3,584 pads (p_6 = 2^-103.30; 3,456: 2^-98.25).
  The six sources are what makes 3,072 enough.
* Keeping the level-0 salts for this circuit only: 58 salts of 32 bytes = 1,856 bytes per proof, and a
  second leaf format in the hardware-wallet verifier. Not needed if Theorem KS is accepted.
* No change of the circuit, the profile or the layout is needed at 3,072 pads.

---------------------------------------------------------------------------------------------------
## 6. Exact-model rank runs for Theorem KS

Transcripts: the real prover's functional path (harness `hinoki-rank-experiment` built from a scratch copy
with `PAD_WORDS = 3072`, mode `x4-dump`, packed_log 13, rates 4,7, slacks 12,11, query work 13, 3,692 data
words, seed 7301, 6 transcripts). Harness result on all 6: every one of the 8,134 unopened
level-0 rows has d_x = 16; level 1: 7 (`logs/ks13_p3072_dump.rust.log`).

Checker `ksa.c` (row builder copied from the validated model `mx.c`; everything else new): exact Gaussian
elimination over GF(2^128). Without options it first compares its 1,344 x 3,072 view matrix with the
harness matrix of the executing prover: 0 mismatches on each of the 6 transcripts. Then, per transcript
and per probe row:

| quantity | claim | observed (6 unmodified transcripts, 6 probe rows each) |
|---|---|---|
| type-1 view rows, coefficient rows of folds 4..6 outside span_U(nc0 + B) | 0 | 0 of 360, 0 of 6 |
| O_s of levels 3, 4, 5 outside span_U(nc0 + B) | (explains the + 8) | 0 of 7 |
| rank_U(nc0 + B); rank_U(T') | + 6 (Step 3) | 1,331; 1,337 |
| rank(T' on Sigma*) | = rank_U(T') (Step 4) | 1,337 |
| lanes(x) modulo T' on U and on Sigma* | 16 - dim Lam_x = 15 (Step 5) | 15, 15 |
| maximum matching, t(pi) | Step 6 | 343 of 343, t = 0; Sigma a partial transversal (0 cluster collisions) |
| rank((nc0 + B) G); rank((V + B) G) | <= rank_U(nc0 + B) + 8 (Step 2) | 1,331; 1,338 (+ 7) |
| rank(T'' G), rank(T'' on Sigma) | delta_s = 0 | 1,352, 1,352 |
| rank((V + B + L) G) | >= rank(T'' G) - delta_d | 1,353 |
| d_x; d_x^B := rank((V+B+L)G) - rank((V+B)G); bound | d_x >= d_x^B >= 14 - dim Lam_x - t - delta | 16 >= 15 >= 13 |
| (A); E_D(x) | | rank 80 of 80; never |

Adversarial variants (positions, points or pad selection overwritten in the model; the mixer scales, q and
all other challenges are those of the real transcript):

| run | change | observed | bound of (a) |
|---|---|---|---|
| `-cluster` (t1) | level-0 positions 0..57, level-1 positions 0..32, probes next to them | d_x = 15 for x = 58, 59, 65, 16 for 300, 8191; d_x^B = 15; rank(nc G) drops to 1,167 | 13: ok |
| `-coll 1` (t2) | first fold-3 point := alpha_x | E_D(x); dim Lam_x = 2; d_x = 14 | 12: ok |
| `-coll 2` (t2) | first header point, z^16 = alpha_x | dim Lam_x = 3; d_x = 15 | 11: ok |
| `-coll 3` (t3) | first fold-0 point (chosen source), z^8 = alpha_x | dim Lam_x = 4 (the maximum of Step 5); d_x = 14 | 10: ok |
| `-coll 5` (t3) | third fold-0 point (no source), z^8 = alpha_x | dim Lam_x = 3; d_x = 14 | 11: ok |
| `-dead 3` (t4) | 3 mixed words re-routed to have all 16 pads in the reserve | t = 3; rank on Sigma drops by 3; d_x = 16 | 10: ok |
| `-dead 12` (t4) | 12 such words | t = 12; d_x = 16 | 1: ok (bound far from tight) |
| `-dead 6 -cluster` (t5) | both | chain holds | ok |
| 2,048 pads (seed 7401) | real transcript at today's pad count | t = 1; d_x = 15 = d_x^B; O adds 6; Lemma 5.1's 13 is 6 | 12: ok |

In all 15 runs the summary line is `RESULT CONSISTENT` (`logs/ksa_battery.summary`, `logs/ksa_t0.log`,
`logs/ksa_p2048_t0.log`). The re-routing of `-dead` swaps pads inside one final lane, so the layout rule
(distinct pads per lane, pad residue != lane) still holds (checked by the program: 0 violations).

Further MEASURED on transcript t0 at 3,072 pads with the earlier model `mx` (`logs/ks3072_t0_mx_g0z.log`):
O modulo nc = 13 of 13; coefficient rows modulo nc on U at gamma_0 = 0: 13 of 14, i.e. (K0) holds on this
transcript (not used by Theorem KS).

What the runs do NOT show: nothing about probabilities (t = 0, delta = 0 in every unmodified run, as
expected); 6 probe rows per run for the chain, not all rows (the harness covers all rows for d_x only).

---------------------------------------------------------------------------------------------------
## 7. Gaps

1. **Circuits 1..7 rest on the profile form of Theorem L0+ (`hyb-scope.md` 4.3), which I did not re-derive.**
   I computed its hypotheses and its value independently. No exact-model rank run exists in my work for
   N = 2^16 or 2^17 (other tasks run those).
2. The general matching tails of section 3 are float64 evaluations (margin 10^-6 relative), with the "B"
   refinement only on terms above e^-110; not an interval certificate. The key-switch authorization tails
   of 5.4 are exact rationals.
3. Theorem KS is PROVED-MOD: D_int and H-ind (as everywhere in these notes; Fiat-Shamir challenges
   treated as independent uniform values, honest prover, one proof); the row/lane table and the
   coefficient-row display of 5.2 (INHERITED from `k0.md` and `t100-lvl0.md`, derived there for the
   2^15 stand-in; the lane structure does not depend on N, and the consequences were MEASURED on 2^13
   transcripts, but I did not re-derive the table symbol by symbol for 5 samples per fold); Lemma P,
   Lemma T, Theorem R+ (INHERITED, proofs read).
4. Nothing here is machine-checked. No Lean file was written (not asked).
5. Theorem KS covers tier 1 (E_0) only. Tier 2 and the level-1 tree are outside this task; at 2,048 pads
   the level-1 rows of key-switch authorization have rank excess 0, at 3,072 they have 7 (MEASURED).
6. Rows 2 and 3 of section 1 (OrchardRecovery, SaplingRecovery) have no digest fixture that I found; their
   data words come from a test run. If these circuits change, the table of section 3 must be recomputed
   (cheap: `scan.py`).
7. Proof-size and prover-cost deltas are argued from the code and the Policy outputs, not measured.
8. `PAD_WORDS` is not bound into the frame or the key digest (section 2): a deployment question, not a
   gap of the proof.

---------------------------------------------------------------------------------------------------
## 8. Files (all under `/tmp/claude-0/s/819529963963/scratchpad/r3k/circuits/`)

* `mb.py` (matching union bound, general graph), `scan.py` (layout, hypotheses and bound per circuit and
  pad count), `ksa_match.py` (exact tails for Theorem KS), `ksbound.py` (Theorem KS bound per pad count),
  `ksa.c` (exact rank checker), `battery.sh`.
* `logs/policy.log`, `logs/datawords_rerun.log`, `logs/mb_selftest.log`, `logs/scan_try.log`,
  `logs/scan_2048_4096_s128.log`, `logs/scan_4608_8192_s512.log`, `logs/ksa_match_3072.log`,
  `logs/ksa_match_scan.log`, `logs/ksbound.log`, `logs/ks13_p3072_dump.rust.log`, `logs/ks13_p2048_dump.rust.log`,
  `logs/ksa_*.log`, `logs/ksa_battery.summary`, `logs/ks3072_t0_mx_g0z.log`, `logs/ks2048_t0_mx.log`.
* `dump/ks3072/` (6 transcripts, 158 MB each), `dump/ks2048/` (1 transcript).
