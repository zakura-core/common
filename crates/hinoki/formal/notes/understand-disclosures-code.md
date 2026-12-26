# Hinoki disclosures inventory (code reading) — agent `disclosures-code`

All paths relative to `/home/user/common/crates/hinoki/`. `F` = F_2^128, `Fp` = Pallas base,
`Fq2` = F_{q^2}, q = 2^64-59. Nothing in the repo was modified. Everything below is read from
the code; numbers marked (est.) are hand-derived, not executed.

## 0. Top-level flow and proof object

`src/proof/prover.rs:60-143` (`prove_with_advice`):
1. witness bits `witness: Packed` (u64 words), resized to 2^log_bits/64 words (l.71-74).
2. `padding = self.opening.pad(&witness)` — bridge pads written into the tail of the bit grid
   (`src/pcs/bitz/mod.rs:156-213`).
3. `CommittedWitness::new(&self.beep, &padding.witness, self.binary_masks)`
   (`src/pcs/mod.rs:250-274`): truncate to `witness_words`, append `binary_masks`, compact-mask,
   RS-encode, salted Merkle tree.
4. transcript absorbs instance, root, frame, mixer seed + 2 binding values (`src/proof/mod.rs:210-226`).
5. `masked_pallas::prove` -> 6. fp64 bit sumcheck `self.bits.prove` -> 7. `Opening::prove`
   (`src/pcs/mod.rs:349-399`): `bitz::reduce` (folds, quotients, GKR) -> binary gate sumcheck ->
   `batch` -> `ring_switch::reduce_masked` -> `beep::prove`.

Wire format (`src/proof/proof_encoding.rs:15-27`): root(32) | mixer_seed(32) | binding values(2x16) |
nonce(8) | pallas stream | fp64 bits proof (25x8 + 40/round) | reduction stream | opening stream
(binary gate sumcheck + ring switch + BEEP).

Verifier (`src/proof/verifier.rs:76-105`) performs no witness-dependent comparison before BEEP
except range/encoding checks, work checks, tau != 0, and the trace-zero test; every algebraic
check is folded into the single packed claim  sum_i q_i * D_i = t  authenticated by BEEP.

## 1. Layout of the committed message

### 1.1 Three nested objects

(a) bit grid `Packed` of 2^log_bits bits (Recovery: 2^22 bits, rows_log=16, columns_log=6;
    bit address = column*rows + row; `Shape`, `src/pcs/mod.rs:43-82`).
(b) "data vector" `D` of `active = data_words = BinaryMasks::committed_words()` F-words
    (`src/pcs/mod.rs:194-196`, `src/proof/keygen.rs:109`):
    `D = [ grid words 0..witness_words | binary_masks ]`, `witness_words = bitz::Layout::end_word()`.
    Grid words >= witness_words must be zero (`src/pcs/mod.rs:256-262`) and are dropped.
(c) physical BEEP message `M` of `words = 2^packed_log` F-words (Recovery 32,768) produced by
    the compact mask (`src/pcs/beep/compact_mask.rs:83-97`).

### 1.2 Physical message M (compact mask), `compact_mask.rs`

`PAD_WORDS = 2048` (l.18). `start = words - active`; `final_lanes = 2^(packed_log - final_log)`
(Recovery 2^(15-8) = 128; `beep/mod.rs:197-203`); `first_block = start - start % final_lanes`,
required `first_block >= 2048` (l.48-52).

| index range | content | randomness |
|---|---|---|
| `0 .. 2048` | pad anchors P[k], `random_fields(2048)` (l.88) | fresh uniform F, 2048 words; **these are the only commitment-level masks** |
| `2048 .. first_block` | zero (l.89; test l.230-234) | public constant |
| `first_block .. start` | `scale(pos) * P[pad(pos)]` (no data; l.92-94) | function of pads only |
| `start .. words` | `D[pos-start] + scale(pos) * P[pad(pos)]` | data masked by one scaled pad |

Mixer (`visit`, l.47-81), keyed by the PUBLIC `mixer_seed` (fresh 32 random bytes,
`beep/mod.rs:219-222`, sent in the proof header): for each final lane `lane in 0..final_lanes`,
positions `pos = first_block+lane, +final_lanes, ...`; each gets a pad index drawn without
replacement from `{k < 2048 : k % final_lanes != lane}` (partial Fisher-Yates, 8 XOF bytes mod
remaining) and a nonzero scale (16 XOF bytes, redraw on zero). So: within one final lane pads are
distinct and never the lane's own anchors; ACROSS lanes pads are reused. Number of mixed positions
= words - first_block (up to 30,720) over 2,048 pads => each pad is used ~ (words-first_block)/2048
times (up to ~15) in different final lanes. `Policy::new` checks (`beep/mod.rs:128-135`):
`data_words.div_ceil(final_lanes) <= 2048 - ceil(2048/final_lanes)` and `view_count() <= 2048`.

Consequences (algebra, exact):
* `M = A*P + iota(D)` with A injective (P itself sits in M[0..2048]); given D, M ranges over an
  affine space of F-dimension exactly 2048.
* There are `(words - first_block) - 2048`-ish independent **pad-free F-linear functionals** of M
  (e.g. `M[pos]/scale(pos) - M[pos']/scale(pos')` when `pad(pos)=pad(pos')`), whose values are
  deterministic functions of D. `extend_weights` (l.99-113) is exactly the map sending a weight
  vector q on D to the physical weight q_ext with `q_ext . M = q . D` (pad-free by construction).
* Interleaving: level-0 code has `lanes = 2^FIRST_FOLD_LOG = 16` (`beep/mod.rs:27`); lane j's
  polynomial has coefficients `M[16 i + j]`, i < 2048 (`interleaved_evaluation_weights`,
  `beep/mod.rs:516-528`); a Merkle leaf = `BLAKE2s(pers "HinokiA1"; salt(32) || 16 words)`
  (`commitment.rs:607-623`); no position/index in the leaf hash. The row at position 0 is the first
  coefficient of every lane = P[0..16] (comment `compact_mask.rs:8-11`).

### 1.3 Data vector D, part 1: grid words `0 .. witness_words` (`bitz/mod.rs:53-214`)

Bit offsets (all in bits of the grid; word = bit/128):

| bit range | content | linear type | notes |
|---|---|---|---|
| `0 .. relation.bits` | witness bits: Pallas slots (`Slot{bit,width}`, value = sum 2^k b), bound cells, word-addition bits, then (separated layout) binary-only bits from `arithmetic_bits` (multiple of `rows`) on (`circuit/relation/separated_binary.rs:323-415`) | deterministic function of the witness/advice | honest prover deterministic; 255-bit slots may be non-canonical only for a dishonest prover |
| `relation.bits .. first_bit` (`first_bit = relation.bits.next_multiple_of(128)`, l.77) | **zero** in the honest prover (grid resized with 0, `prover.rs:74`; `pad()` only fills from `first_bit`). docs/piop.md l.52-56 calls them "free" (unconstrained for a cheating prover) | constant 0 | <128 bits |
| `first_bit + 128*i`, i < folds = active_columns*2 (Recovery 44*2 = 88) | **row-fold XOR pads**: low `fold_bits = 64+rows_log` (Recovery 80) bits used; high 48 bits of each 128-bit slot random and unused by any message | uniform bits (`random_fields`, l.166-171) | used l.523-526 |
| `column_start + 64*i`, i < COLUMNS=25 (`column_start = first_bit + folds*128`) | **bridge-sum XOR pads**: low `column_bits` (<=63) bits used (`fp64_bit_sumcheck.rs:181-182`); rest random, unused | uniform bits | passed as `padding.witness.words[column_start/64..][..25]` (`prover.rs:108`) |
| gap up to `round_start = (column_start + 25*64).next_multiple_of(128)` | 64 random unused bits | uniform | |
| `round_start + 128*i`, i < 2*log_bits (Recovery 44 words) | **fp64 bit-sumcheck round pads**: one Fq2 per 128 bits (two canonical 64-bit coordinates < q), rejection-sampled (l.172-187) | uniform over Fq2; NOT uniform over 128-bit strings | 2 per round: constant & quadratic coefficient |
| `pallas_start + 256*i`, i < `pallas.words()` (`pallas_start = round_start + log_bits*256`) | **Pallas pads**: canonical 32-byte repr of Fp (bit 255 = 0), `Fp::from_uniform_bytes` of 64 random bytes (l.188-207), then `masked_pallas::Layout::prepare` overwrites every third word of each triple with the product `c = a*b` (`masked_pallas.rs:85-99`) | uniform Fp except triple products (Fp-nonlinear function of two other pads) | 2 F-words per pad |
| `quotient_start + 64*i`, i < 1+CONGRUENCES = 6 (`quotient_start = pallas_start + 256*pallas.words()`) | **quotient XOR pads**: low 24 bits used (QUOTIENT_BITS=24, l.44), 40 high bits random unused | uniform bits | slot 0: Pallas quotient; 1..3: three primes; 4,5: two fp64 coordinates |
| to `end_word*128` (`end_word = ceil((quotient_start+6*64)/128)`) | random, unused | uniform | |

`pad()` first fills the entire range `first_bit .. end_word*128` with fresh random words, then
rewrites the Fq2 and Fp regions; all "unused" bits above are therefore uniform random, not zero.

### 1.4 Data vector D, part 2: `binary_masks` (`pcs/mod.rs:194-239`), all F-words

`sample()` draws `committed_words - witness_words - 1` uniform words, then `prepare`s triples and
appends `blind^2`. Order:

| sub-range | words | content |
|---|---|---|
| GKR round masks | `gkr.round_words` | one fresh word per GKR sumcheck round field (`transcript_masks.rs:153-161`) |
| GKR triples | 6 per layer: `[a,b,c=a*b,a',b',c'=a'*b']` (`transcript_masks.rs:8,75-81`), `layers = rows_log + 1` | a,b mask the two children; (a',b',c') sacrificial; c, c' are **F-nonlinear functions of committed words** |
| circuit round masks + triples | `CircuitMasks::words()`; `for_circuit(arity)`: 1+2*arity round words, +1 layer per temporary level (`extend_circuit`) | same structure, for the binary gate sumcheck |
| ring-switch sumcheck masks | `2*rounds`, rounds = log_bits | `(a_i, b_i)` per round (`ring_switch/mod.rs:39-44, 601-614`) |
| trace seeds | 128 (`trace_packing.rs:14-15`) | `s_k` |
| blind | 1 | `r` |
| blind square | 1 | `b = r^2` (`pcs/mod.rs:236-237`) — F_2-linear (Frobenius), not F-linear, function of r |

Recovery (est., from shape rows_log=16, columns_log=6, active_columns=44): GKR layout =
`MaskLayout::new(shape).with_tree(24,1)` (`bitz/mod.rs:151-154`): round_words = sum_{d<16} 2(8+d)
+ 2*24 = 544, layers = 17, words = 544 + 102 = 646. Ring switch: 44 + 130 = 174. Bridge-pad
region: 88 + 13 + 44 + 2*pallas.words() + 3 words. The Recovery relation (orchard repo) is not in
this checkout so `relation.bits`, `pallas.words()` and the circuit mask count are not known here.

### 1.5 Summary of "which words are what" in M

* witness-only words (deterministic in witness): `M[start + w] = W_w + scale*P[pad]`, w < first_bit/128.
* prover-random data words (bridge pads, binary masks): `M = R + scale*P[pad]`, R random (subject
  to the structure above).
* pad anchors: `M[0..2048] = P`. Zero words: `M[2048..first_block] = 0`. Filler:
  `M[first_block..start] = scale*P[pad]`.
* Words of D beyond `active`: none (D has exactly `active` words; `mask()` rejects nonzero tail).

## 2. Inventory of prover messages (in transcript order)

Legend. "committed" = the masking randomness is a word/bit range of D (so it is inside the BEEP
message and subject to the final linear claim). "fresh" = never committed. Linear type is in terms
of the committed data D.

### 2.0 Header
| # | message | function | type | masked by |
|---|---|---|---|---|
| H1 | Merkle root R0 (32 B) | root of salted tree over RS(M) rows; leaf = BLAKE2s(salt_i ‖ row_i) | hash | per-row salts: 32 bytes at offset 32*i of keyed BLAKE2Xs("Hinoki/S1/row-salts") under a fresh uncommitted seed (`beep/mod.rs:432-434`, `commitment.rs:121-151`, `suite.rs:39-41`) |
| H2 | mixer seed (32 B) | fresh random, public | independent of witness | — |
| H3 | 2 binding evaluations (`BINDING_SAMPLES=2`) | `dot(M, w_z)`, w_z = interleaved evaluation weights at points z from transcript("Halo2 BEEP witness binding v1"; root, frame, data_words, seed) (`beep/mod.rs:259-283`) | **F-linear in M** (hence in P and D) | only the compact pads P (no dedicated mask) |
| H4 | nonce (8 B) | first valid 10-bit work nonce (`sumcheck.rs:91-100`) | deterministic function of transcript | — |

### 2.1 Pallas stream (`masked_pallas.rs`, `pallas_gate_sumcheck/mod.rs`) — field Fp
Pads `padding.arithmetic[idx]` = committed Pallas pad idx at bits `pallas_start + 256*idx`.
`Layout.messages = 1 + degree*rounds + terminals`; pad indices 0..messages for messages in order,
then triples.

| # | message | clear value | type in witness | mask |
|---|---|---|---|---|
| P1 | linear claim (`reduce`, l.398-405) | `sum_slots batch.words[i]*values[i]` | Fp-linear in slot values (integer-linear in bits mod p) | `+ pads[0]` committed, one-time |
| P2 | gate sumcheck rounds: `degree` coefficients per round, `rounds` rounds (`pallas_gate_sumcheck/mod.rs:199-218`), each followed by a grind nonce | coefficients of sum of products of `degree` affine forms of slot values (+ lookup-selection cubic group) | Fp-polynomial of degree <= `degree` (2..6; >=3 with selections) in witness values | `+ pads[index]` committed, one pad per coefficient |
| P3 | terminals: `terminals` factor values (l.224-235) | each a folded affine form of witness values at the sumcheck point | Fp-linear in witness values | `+ pads[index]` committed |
| P4 | per product (`masked_product`, l.253-272): `x = left + pads[a]`, `y = right + pads[b]` | left/right = (affine form of earlier pads + announced) i.e. true factor values | Fp-linear in witness for first-level; nested products (degree 3+) have `left` = earlier true product (nonlinear in witness) | committed triple words a, b |
| P5 | sacrifice (l.274-299; per product if products < 4, else once): `d = pads[a] - tau*pads[a']`, `e = pads[b] - pads[b']` | pads only | Fp-linear in committed pads, **witness-independent** | a', b' fresh-uniform committed words mask a, b |
| P6 | batched product check when products >= 4 (`check_batched_products`, l.304-366): 2 fields per round (`dot_round` of pad tables a_i and w_i*b_i) + one masked product + sacrifice | **bilinear in committed pads only**, witness-independent | `+ pads[batch_start + 2*round(+1)]` committed |
| P7 | grind nonces (gate rounds, projection eta, final eta) | deterministic in transcript | — | — |

Result: `Claim { announced, weights }` — an Fp-affine form in the Pallas pads which must equal the
weighted slot sum (`finish`, l.368-389); checked later through the bridge.

### 2.2 fp64 bit sumcheck (`fp64_bit_sumcheck.rs`, `bit_sumcheck.rs`)
| # | message | clear value | type | mask |
|---|---|---|---|---|
| B1 | 25 bridge column sums (8 B each) | `S_k = sum_i sum_{h+l=k} w_{i,h} x_{i,l}` integer < 2^column_bits (`column_sums`, l.142-152) | **integer-linear** in witness limb values (20-bit digits) | XOR with low `column_bits` bits of committed column pad k (l.181-182): `S_k ^ (pad & mask)`; perfect one-time pad on `column_bits` bits; F_2-affine in pad bits given the announced value |
| B2 | per round (log_bits rounds; Recovery 22): constant & quadratic coefficient in Fq2 + 8 B nonce (`bit_sumcheck.rs:268-322`) | sumcheck of `sum_a weight(a)*bit(a)` | **Fq2-linear in witness bits (integer bits embedded in Fq)**; not F_2-linear | `+ masks[round][0|1]` = committed Fq2 round pads (uniform in Fq2) |

No terminal evaluation is sent: `Terminal.value` is computed by both sides from B1/B2
(`fp64_bit_sumcheck.rs:196-200, 278-294`). The witness run here is the arithmetic-only witness
(binary-only columns zeroed, `prover.rs:96-101`).

### 2.3 BitZ reduction stream (`bitz/mod.rs:479-722`, `gkr/*`) — transcript "Halo2 BitZ Akita reduction v1"
| # | message | clear value | type | mask |
|---|---|---|---|---|
| R1 | `folds` masked row folds (ceil(fold_bits/8) B each; Recovery 88 x 10 B) (l.520-530) | `s_{j,k} = sum_i d_{i,k} b_{i,j}` integer < 2^(64+rows_log), computed from the UNPADDED witness `p.data` | **integer-linear** in witness bits | XOR with fold_bits bits of committed pad at `first_bit + 128*i` |
| R2 | masked Pallas bridge quotient (3 B) (`fingerprint_bridge`, l.360-383) | integer k with `sum_terms coef*bit - target = k*p`; terms = column-pad bits (signed by announced B1 bits) and all 256 bits of each Pallas pad with nonzero claim weight (`pallas_bridge`, l.325-358) | integer function of **pads only** given the transcript (the witness enters only through announced values) — it is the carry of an integer identity in pad bits | XOR 24 bits of committed quotient pad 0 |
| R3 | 3 per-prime quotients (3 B each), after sampling 3 primes (`congruence`, l.280-323) | `floor(sum_{bits set} residue / prime)` over column-pad bits, Pallas-pad bits and the 24 bits of quotient pad 0 | integer in pad bits (witness-independent given transcript) | XOR 24 bits of quotient pads 1..3 |
| R4 | 2 fp64-coordinate quotients (3 B each) (`fp64_equation`, l.440-477; l.551-567) | quotient mod q of the integer combination of: fold-pad bits (signed by announced R1), Fq2 round-pad bits, column-pad bits | integer in pad bits | XOR 24 bits of quotient pads 4,5 |
| R5 | root-point challenge block nonce, then GKR (`gkr/mod.rs:802-1151`): for each sumcheck round 2 fields (`reduce_round`, l.1131-1151): endpoint & leading coefficient | sums of products of two child tables; data leaves are `1 + (g^{d_{i,k}} - 1) b_{i,j}`, auxiliary leaves are `Factor`s over pad bits / constants (`bitz/mod.rs:724-756`) | **F-nonlinear (products of up to 2^rows_log affine-in-bit leaves)** in witness bits and pad bits | `+ pads[next_word]` — committed GKR round-mask word, each used once (`transcript_masks.rs:143-161`) |
| R6 | per GKR layer (17 layers): 2 masked children (`children`, l.163-173) | two child evaluations (nonlinear as above) | F-nonlinear | `+ pads[a]`, `+ pads[b]` (triple words) |
| R7 | per GKR layer: `d = pads[a] + tau*pads[a']`, `e = pads[b] + pads[b']` (`product`, l.194-205) | pads only | F-linear in committed mask words | a', b' |
| R8 | nonces for every `exchange.scalar()/challenge()` (2 or 8 B) | deterministic in transcript | — | — |

GKR root is public: `root = sum eq(point) * g^{announced fold}` (l.600-609). Output: weights on
witness bits (row x column tables), sparse weights on pad bits (`padding`), and `mask_weights` on
GKR mask words; target F (public). All GKR product checks/sacrifice checks become F-linear claims on
committed mask words (`finish`, `transcript_masks.rs:217-235`).

### 2.4 Opening stream part 1: binary gate sumcheck (`binary_sumcheck.rs:29-328`) — transcript "Halo2 BitZ ring switch v1" (absorbs the whole reduction stream)
| # | message | clear value | type | mask |
|---|---|---|---|---|
| G1 | masked linear term (l.66) | weighted sum of gate linear parts | F-linear in witness bits (operand bits) | `+` circuit round-mask word (committed) |
| G2 | per round (arity(products) rounds): constant, quadratic (l.73-74) | sumcheck of `sum_i weight_i * a_i * b_i` over product operand bits | **F-quadratic** in witness bits (operands may be temporaries = nonlinear functions of committed bits, not themselves committed) | `+` circuit round-mask words (committed) |
| G3 | 2 masked children (l.94), then `d`, `e` (sacrifice, l.95) | operand MLE evaluations at the point; d,e pads only | F-linear in operand bits | triple words (a,b), (a',b') |
| G4 | per temporary level (`reduce_layer`, l.283-328): masked child term, 2 per round, 2 children, d, e | same pattern | F-quadratic | committed circuit mask words |
| G5 | nonces | — | — | — |

Not messages (derived): `batch()` absorbs the arithmetic and binary targets, samples beta
(`pcs/mod.rs:437-470`); separated bindings sample a weight seed from the transcript.

### 2.5 Opening stream part 2: ring switch (`ring_switch/mod.rs`, `trace_packing.rs`)
| # | message | clear value | type | mask |
|---|---|---|---|---|
| S1 | per round (log_bits rounds): `c0`, `c2` (`message_round`, l.601-614) | binary opening sumcheck of the batched weight table against the PADDED grid bits (witness + bridge pads) | **F-linear in grid bits** (bits embedded in F; i.e. F_2-linear in the bits, F-linear in "bit as field element") | `+ masks[2*round]`, `+ masks[2*round+1]` committed ring-switch masks. (Mask polynomial is `(a_i + b_i(X_i^2+X_i)) * prod_{j>i} X_j`, l.85-99.) |
| S2 | 128 trace-zero values `U_k` (`trace_packing.rs:88-123`) | `U_k = s_k^2 + s_k + dual_k * mask_eval + rho*target_bit_k + sum_i [..] dual * slice_i`, `slice_i = sum_w e_{w,i} M'_w` (XOR of selected padded-grid words), `mask_eval = dot(all affine+ring-switch mask words, weights)` | **F_2-linear in D**: F-linear in grid words and in GKR/circuit/ring-switch mask words; only F_2-linear in the seeds (`s^2+s`) | `s_k^2 + s_k` — uniform over the trace-zero hyperplane (127 bits); honest `Z_k` has trace 0 so `U_k` is uniform on the hyperplane. Seeds committed (128 words) |
| S3 | blinded combination `A = r + sum_k delta_k s_k` (l.127-130) | pads only | F-linear in committed seeds and blind | `r` committed; `b = r^2` also committed |
| S4 | nonces | — | — | — |

Output packed claim (`trace_packing.rs:135-160`): weights over
`[grid words 0..witness_words | affine masks | ring-switch masks | 128 seeds: gamma_k + eta*delta_k | r: eta | b: 1]`,
`target = dot(gamma,U) + rho*B(target) + A^2 + eta*A`. This is the single claim `q . D = t`.

### 2.6 Opening stream part 3: BEEP (`beep/mod.rs:760-1010`) — transcript "Halo2 BEEP opening v1"
Weights are first extended with `extend_weights` (pad-free functional). All field messages below are
**F-linear in the current (folded) message**, i.e. F-linear in M = A*P + iota(D); they have no
dedicated masks — the compact pads P are the only hiding.

| # | message (line) | function |
|---|---|---|
| E1 | per fold (4 at level 0, `second_fold_log`=3 at level 1): `2*fold_samples` DEEP evaluations (l.837) | evaluations of the two halves (even/odd words) at transcript points; first fold uses interleaved weights |
| E2 | per fold: 2 fold-polynomial coefficients (l.851): `sum f0*w0`, `sum (f1+f0)(w1+w0)` | linear in message (bilinear with public weights); the linear coefficient is implied by the running claim |
| E3 | level-1 root (l.910-914) | salted Merkle root of RS(folded message, 2048 words, 8 lanes, rate 1/256); **fresh salt seed; the folded message receives NO new masking** |
| E4 | level-1 binding claims (l.920) `binding_samples` evaluations of folded message | linear |
| E5 | level-0 opened rows: `queries` x 16 words (l.947), Recovery 37 rows | codeword rows = evaluations of the 16 lane polynomials at the queried position |
| E6 | level-0 siblings (l.950) and 37 salts (l.953) | sibling digests are hashes of UNOPENED leaves / subtrees; salts of opened rows only |
| E7 | final message: 2^final_log = 256 words (l.901) | the fully folded message (each word = eq-weighted combination of one final-fold block of 128 words of M) |
| E8 | level-1 opened rows: `queries` x (8-1) words (`final_rows`, l.943; omitted lane reconstructed from E7), Recovery 28 rows; siblings; 28 salts | |
| E9 | work nonces (8 B) before each fold challenge, batching challenge, query sampling | deterministic |

Verifier-side rejection of first fold challenge x = 0 (l.867).

`view_count()` (`beep/mod.rs:143-162`) counts exactly: 2 + sum over folds (2*fold_samples+2) +
queries*(lanes - [final level]) + level-1 binding samples + 2^final_log, and `Policy::new` requires
it to be <= 2048. Hand estimate for Recovery (`beep-mask-pallas-compact:6-8~14-10`, k=3, 18-bit
grinding; 37 and 28 queries per docs): 2 + (14+14+12+12) + 592 + 2 + 36 + 196 + 256 = **1136 (est.)**,
i.e. roughly 912 of the 2048 pad dimensions are not consumed by counted linear views, if all views
are linearly independent on P. NOT executed; someone should compute `view_count()` in code.

## 3. Structural facts relevant to "ZK without salts"

1. **Every pre-BEEP message is one-time padded by a distinct committed pad** (Fp-additive,
   Fq2-additive, XOR on exactly the needed bit-width, F-additive, or trace-zero `s^2+s`), or is a
   function of pads only (sacrifice openings d,e; batched Pallas product rounds; quotients R2-R4;
   A). I found no pre-BEEP message that is an unmasked function of the witness. Each mask word is
   used for exactly one message (counters `messages`, `next_word`; triple a/b used once for a child
   and once in d/e together with fresh a'/b'). So conditioned on the witness, the pre-BEEP stream
   is a bijective image of the D-randomness it consumes (up to: Pallas pad bias 2^-256 from
   `from_uniform_bytes`; triples c=a*b; b=r^2), and conversely **given (witness, pre-BEEP
   transcript) essentially every consumed pad word of D is determined** (pad = message - clear).
   Residual D-entropy given (witness, pre-BEEP view): only the unused bits (48 high bits x folds,
   64-column_bits x 25, 64-bit gap, 40 x 6 quotient bits, tail bits) and the sacrificial words
   constrained by d,e (a',b' are determined by d,e,a,b,tau; c,c' determined) — i.e. D contributes
   only O(folds*48 + ...) free bits (Recovery ~ 88*48 + 25*(64-column_bits) + 64 + 240 bits, est.),
   all sitting in a few dozen specific words.
   => After the sumchecks, **the 2048 compact pads P are essentially the only remaining entropy
   of M conditioned on (witness, pre-BEEP view)**. The claim "leaves have lots of intrinsic
   entropy" must therefore be argued from P alone: 2048 words minus the BEEP linear views
   (<= view_count, est. 1136 for Recovery) minus nothing else.
2. **All BEEP disclosures are F-linear in M**, and M = A*P + iota(D). The packed claim functional
   is pad-free by construction. So the remaining-entropy question is pure F-linear algebra over
   F_2^128 on the 2048-dim pad space with the public mixer matrix A (depends on mixer seed) and
   public challenge-dependent view matrix V: an unopened level-0 row x is `L_x(P) + c_x(D)`; it is
   unpredictable given (view, witness, D) iff rowspace(L_x) is not contained in rowspace(V*A)
   (+ pad-free functionals). The "dangerous middle case" (leaf deterministic in (view, witness) but
   not in view) is exactly `rowspace(L_x) ⊆ rowspace(V A)` with `c_x(D)` witness-dependent.
3. **Level-1 commitment (E3) has no fresh mask**: its 2048-word message is the 16x fold of M; its
   leaves (8 words) are linear in the same P. The final message (256 words, E7) is public and fixes
   one linear combination of every level-1 row (that is why one lane is omitted in E8), so an
   unopened level-1 row has at most 7 free words. Any salt-removal proof must treat BOTH trees.
4. Leaf hash has no position binding (`hash_salted_leaf(row, salt)`); without salts equal rows give
   equal digests and one hash query tests a guess against all leaves at once (union bound over
   2^17 level-0 / 2^16 level-1 positions unless per-row rank >= 2 words is shown).
5. Known public structure in M: zeros in `[2048, first_block)`; `M[first_block..start]` pure scaled
   pads; honest zero bits in `relation.bits..first_bit`; Fp pad words have top bit 0 and canonical
   range; Fq2 pad coordinates < q; nonlinear relations c=a*b (GKR/circuit triples in F; Pallas
   triples in Fp), b=r^2. These make D non-uniform but they involve prover randomness only.
6. Sources of fresh UNCOMMITTED randomness: the two salt seeds (level 0, level 1), nothing else.
   The mixer seed is fresh but public. Everything else random is committed inside M.
7. Deterministic/public-derivable items: all work nonces (first valid nonce), GKR root, targets.

## 4. Things not done / caveats
* Low-memory / device prover paths (`lowmem`, `commit_salted_roots`, `bit_sumcheck_lowmem`,
  factored folds) were not audited line by line; they are intended to produce identical bytes.
* I did not run code. `view_count` = 1136 and the Recovery mask-word counts are hand estimates.
* `circuit/` was read only as far as needed for the grid layout (slots, separated binary regions).
