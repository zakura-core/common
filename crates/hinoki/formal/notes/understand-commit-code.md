# understand-commit-code: what Hinoki commits, masks and opens (code reading)

Repo `/home/user/common`, crate `crates/hinoki`, HEAD `deab2d3`. All paths below are relative to
`crates/hinoki/src`. Nothing in the repo was modified. Everything here is read from code; numbers marked
(test-pinned) are asserted by unit tests in `pcs/beep/mod.rs:1149-1199`; other numbers are my arithmetic
from the formulas in the code (not executed).

## 0. Parameters ("Recovery" profile)

- Profile string (`proof/tests/known_answers.rs:17-23`): `ladder = "beep-mask-pallas-compact:6-8~14-10"`,
  `row_log = 16`, `recursive_k = 3`, `query_grinding = 18`.
- `proof/keygen.rs:178-185` -> `Policy::new(packed_log = shape.log_packed_len(), inverse_rate_logs = [6, 8],
  query_work = 18, second_fold_log = 3, data_words = binary_masks.committed_words(), slack_logs = Some([14, 10]))`.
- `Policy::new` (`pcs/beep/mod.rs:81-137`): `packed_log = max(packed_log, ceil_log2(data_words + 2048))`;
  level 0 has `lanes_log = FIRST_FOLD_LOG = 4`, rate 2^-6; level 1 has `lanes_log = 3`, rate 2^-8.
  Rejected unless `view_count() <= PAD_WORDS (2048)` and
  `ceil(data_words / final_lanes) <= 2048 - ceil(2048 / final_lanes)` (mod.rs:128-135).
- Field F = GF(2^128) (`binary_field::F128`), serialised as 16 little-endian bytes (`binary_field.rs:22`).
- Recovery: packed_log = 15 (N = 32,768 words; docs/protocol.md s.8), final_log = 15 - 4 - 3 = 8 (256 final words),
  final_lanes = 2^(15-8) = 128.
- `data_words` for the real Recovery circuit is NOT in this repo (circuit lives in orchard). It equals
  `witness_words + affine_words + 2*rounds + ring_switch::MASK_WORDS` (`pcs/mod.rs:194-196`) and must be
  <= 32,768 - 2,048 = 30,720 to keep packed_log = 15. The unit test stand-in uses 30,100 (mod.rs:1164).
  **Open: exact Recovery data_words.**

Derived security parameters for this profile (test-pinned, mod.rs:1164-1198):

| | level 0 (witness oracle) | level 1 (folded oracle) |
|---|---|---|
| message words | 2^15 = 32,768 | 2^11 = 2,048 |
| lanes per row | 16 | 8 |
| coefficients per lane polynomial | 2^11 = 2,048 | 2^8 = 256 |
| rate | 1/64 | 1/256 |
| rows = Merkle leaves (`Code::positions`, commitment.rs:84) | 2^17 = 131,072 | 2^16 = 65,536 |
| codeword symbols | 2,097,152 | 524,288 |
| distinct queried rows | 37 | 28 |
| Johnson list bound | 4780 | 430 |
| fold_work / batch_work bits | 17 / 13 | 16 / 9 |
| DEEP samples per fold | 6,6,5,5 | 5,5,5 |
| multiproof siblings (min..max) | 15..434 | 12..312 |
| binding/pin samples | 2 (header) | 2 |

`view_count() = 1136` (test-pinned); opening wire carries 1,134 field elements, 18 PoW nonces (8 bytes), 1 new
root, 65 salts (32 bytes each), plus siblings. Fixed bytes = 1134*16 + 18*8 + 32 + 65*32 = 20,400; salts are
2,080 of those bytes (what removal would save, out of a ~62.9 kB proof).

## 1. Merkle trees built by the prover

There are exactly TWO Merkle trees in a proof, and BOTH are salted:

1. **Witness oracle R0** - `CommittedWitness::new` (`pcs/mod.rs:248-274`) -> `beep::commit(policy.initial_params(), &message)`
   (`pcs/beep/mod.rs:432-434`) -> `Code::commit_salted(message, random_seed())` (`pcs/commitment.rs:121-174`).
2. **Level-1 (folded) oracle R1** - inside the opening, after the 4 first-level folds:
   `commit(new_params, &state.message)` (`pcs/beep/mod.rs:909-911`), same function, a FRESH salt seed.

There is no third oracle: after the 3 second-level folds the 256-word final message is sent in the clear
(mod.rs:899-905). The only unsalted leaf hasher (`hash_leaf`, personal `HinokiL1`, commitment.rs:455-463, 602-605)
is `#[cfg(test)]`. (docs/protocol.md:153 "deterministic salt LE32(layer)||LE32(position)" is about the
application's note-commitment trees proven inside the circuit, not about prover oracles.)
`lowmem` (`commit_salted_roots`, commitment.rs:178-202) builds the identical tree, only not storing the lower
`log` levels; values are byte-identical.

### Encoding (interleaved Reed-Solomon in the additive "novel" basis)

- `message[lanes*i + lane]` is coefficient i of lane polynomial P_lane (commitment.rs:204-219, 329ff; test at 1037-1050).
- Row at position p in [0, rows): `row(p)[lane] = sum_{i < 2^(message_log - lanes_log)} B_i(alpha_p) * message[lanes*i + lane]`,
  where `alpha_p = F::from_bits(p)` (the element whose bit pattern is p; the evaluation domain is the F_2-span of
  the first 17 (resp. 16) polynomial-basis elements, AND CONTAINS 0), and B_i = prod_{k in bits(i)} S_k with S_k
  the normalised subspace polynomial vanishing on span(beta_0..beta_{k-1}), S_k(beta_k) = 1 (`NovelBasis`,
  commitment.rs:263-304). deg B_i = i. B_0 = 1, so `row(0) = message[0..lanes]` verbatim.
- Useful identity: alpha_{p xor 1} = alpha_p + 1, S_0(x+1) = S_0(x)+1, S_k(x+1) = S_k(x) for k >= 1, hence
  `row(p) + row(p^1) = sum_k B_{2k}(alpha_p) * message[lanes*(2k+1) + lane]` (sibling leaves are closely related).

### Leaf / node preimages (exact bytes)

- Leaf (`hash_salted_leaf`, commitment.rs:607-622): `BLAKE2s-256(personal = "HinokiA1", input = salt[32] || row[0].to_bytes() || ... || row[lanes-1].to_bytes())`.
  Level 0: 32 + 16*16 = 288 bytes. Level 1: 32 + 8*16 = 160 bytes. No position, no level index, no root/instance
  binding in the leaf preimage (only the personalization string).
- Node (`hash_node`, commitment.rs:591-600): `BLAKE2s-256(personal = "HinokiN1", left[32] || right[32])` (one block).
- Salt for row p (commitment.rs:148-150, 759-775): bytes [32p, 32p+32) of the BLAKE2Xs stream
  `suite::salts(seed)` = keyed BLAKE2Xs, key = 32-byte `seed`, message `"Hinoki/S1/row-salts"` (suite.rs:39-41).
  `seed` = `random_seed()` (mod.rs:453-476: OS RNG; device mode: keyed hash of device randomness under a
  witness-derived key). One seed per oracle, so all 131,072 (65,536) salts are a PRF/PRG expansion of 256 bits.

## 2. The compact mask (`pcs/beep/compact_mask.rs`)

Logical data (`pcs/mod.rs:248-266`): `D = [packed witness words (witness_words) ; binary_masks]`, length A = data_words.
`binary_masks` = `BinaryMasks::sample` (mod.rs:230-240): random field elements (from one `random_fields` call =
one 32-byte seed expanded with keyed BLAKE2Xs `"Hinoki/S1/field-masks"`), post-processed by `gkr.prepare` /
circuit `prepare`, last word = blind^2. So D already contains the pads used by the masked sumchecks/GKR/ring switch.
**Apart from R0 and the 2 header binding evaluations (which are absorbed before the circuit challenges, so the challenges depend on r through Fiat-Shamir), every prover message before the BEEP opening is a function of D, the challenges and other non-committed randomness, never of the 2,048 compact pads r** (structural reading, not line-by-line audited for bitz/gkr/ring_switch): the
packed claim `sum_i q_i D_i = t` is re-expressed on the physical message with `extend_weights`, and
`<extend_weights(q), m> = <q, D>` identically (compact_mask.rs:99-113, test 186).

`Layout { words: N = 2^packed_log, active: A, final_lanes: Lf = 2^(packed_log - final_log) }` (mod.rs:198-204);
Recovery: N = 32,768, Lf = 128.

`Layout::mask` (compact_mask.rs:83-97) and `visit` (47-81):

- `start = N - A`; `first_block = start - (start mod Lf)`; requires `first_block >= 2048`.
- `message[0..2048] = r` : 2,048 "pad"/anchor words = `random_fields(2048)` = keyed BLAKE2Xs
  (`"Hinoki/S1/field-masks"`) of ONE fresh 32-byte seed (mod.rs:478-491). So r has 256 bits of true entropy and is
  only pseudorandom in F^2048 (same status as today's salts).
- `message[2048..first_block] = 0` (unoccupied/free words; test at compact_mask.rs:230-234).
- "Occupied"/mixed words = every position `pos in [first_block, N)`: `message[pos] = d(pos) + s(pos) * r[pi(pos)]`,
  with `d(pos) = D[pos - start]` if `pos >= start`, else 0 (filler words completing the first data block: they
  hold a scaled pad only and get zero opening weight).
- Mixer (public, from the public 32-byte `mixer_seed`, itself `random_seed()` chosen by the prover independently
  of r; `mod.rs:219-222`): stream = BLAKE2Xs over `domain("Halo2 BEEP compact mixer v1") || seed`. For each final
  lane `l in 0..Lf` in order: `available = [j in 0..2048 : j mod Lf != l]` (2048 - 2048/Lf = 2,032 pads for
  Lf = 128); for the i-th block (`pos = first_block + l + Lf*i`): read 8 bytes, `j = i + (u64 mod (len - i))`,
  swap (partial Fisher-Yates => pads are DISTINCT within one final lane), then read 16 bytes for the scale,
  retry while zero. So: `pi(pos) mod Lf != pos mod Lf`; `pi` injective on each residue class mod Lf; `s(pos) != 0`.
  (Slight modulo bias in j, irrelevant.)

### Matrix form

Let B = (N - first_block)/Lf be the number of occupied blocks (B <= 240). With r in F^2048 and d in F^(Lf*B)
(d = zero filler then D):

```
m = G r + [0; 0; d],     G = [ I_2048 ; 0_{(first_block-2048) x 2048} ; S ]   (N x 2048, rank exactly 2048)
```

S is (Lf*B) x 2048, exactly one nonzero entry per row (`S[pos, pi(pos)] = s(pos)`), and within the B rows of one
residue class mod Lf the nonzero columns are distinct and avoid the 2048/Lf = 16 columns congruent to that
residue. So the masked message is uniform on a coset of a 2048-dimensional F-subspace of F^32768 (NOT uniform
on F^32768); the coset is determined by D and the subspace by the public mixer seed. Each pad is reused on
average (Lf-1)*B/2032 times (about 14.75 for B = 236, 15 for B = 240), across different final lanes.

Example A = 30,100: start = 2,668, first_block = 2,560, zeros at 2,048..2,559 (512 words), 108 filler words at
2,560..2,667, B = 236, 30,208 mixed words.

Module-doc caveat verbatim (compact_mask.rs:3-6): "The lane rule covers the tested Boolean fold schedules. Joint
hiding for the full Fiat-Shamir transcript remains an open argument."

### Row functionals in terms of r (what a leaf "contains")

Level-0 row p, lane lam in 0..16 (lam is the position residue mod 16; each level-0 lane contains the 8 final
lanes lam + 16k):

```
row0(p)[lam] = sum_{i<128} B_i(a_p) r[16 i + lam]                              (anchor part: degree < 128 poly)
             + sum_{i >= first_block/16} B_i(a_p) ( d[16 i + lam] + s(16i+lam) r[pi(16i+lam)] )
```

i.e. `row0(p) = E_p m`, `E_p = (B_0(a_p), ..., B_2047(a_p)) (x) I_16` (16 x 32768), and as a function of r it is the
16 x 2048 matrix `E_p G` plus a D-dependent constant. The whole level-0 codeword (2,097,152 symbols) is an affine
image of only 2,048 F-unknowns; any single lane polynomial has 2,048 coefficients, of which only 128 are "pure"
pads; the other coefficients share pads with the other 15 lanes.

## 3. What the BEEP opening reveals (`prove_or_verify`, `pcs/beep/mod.rs:769-1005`)

Header (before the circuit challenges): `mixer_seed` (32 bytes, public) and **2 binding evaluations**
(`Policy::bind`, mod.rs:276-283): for z_1, z_2 = Fiat-Shamir of (R0, frame, data_words, mixer_seed) under domain
`"Halo2 BEEP witness binding v1"`, value = `sum_l z^l P_l(z^16)` (weights `B_c(z^16) * z^l` on m[16c+l]).

Then, with claim_0 = gamma_0 * t + gamma_1 * bind_1 + gamma_2 * bind_2:

**Level 0 (message 2^15 -> 2^11, 4 folds; fold k halves adjacent pairs, m'[i] = m[2i] + x (m[2i+1] + m[2i])):**
- per fold: s out-of-domain points (s = 6,6,5,5), **2s DEEP evaluations** (for each z: the two inner products of
  the even-indexed and odd-indexed words of the current message with a weight vector; first fold weights
  `B_c(z^8) z^j` (interleaved, 8 half-lanes), later folds `B_i(z)` over the pair index, mod.rs:818-850),
  **2 fold-polynomial coefficients** h(0) and the quadratic coefficient (851-859), one PoW nonce, challenge x
  (first-fold x = 0 is rejected, 867), another PoW nonce + batching gamma. Field elements: (12+2)+(12+2)+(10+2)+(10+2) = **52**.
- new root R1 (32 bytes; hash of the level-1 tree over m1 with its own salts), then **2 pin evaluations** of m1
  (`<m1, B(z)>`, 2^11-coefficient single polynomial, z from transcript after R1; 915-923).
- PoW (18 bits), then **37 distinct positions** in [0, 2^17) (`positions`, 715-721, low 17 bits of transcript
  field elements, deduplicated; position 0 is not excluded). For each: the FULL row, **16 lanes** = **592**
  field elements; the multiproof siblings (15..434 hashes, includes leaf hashes of unopened neighbour rows and
  roots of unopened subtrees); and the **37 salts** of the opened rows only (953-955).
- Verifier folds each opened row with `eq(x_0..x_3)` (16 weights) to get m1's evaluation at alpha_p (a degree < 2048
  evaluation at a point of the level-0 domain) and batches the 2 pins + 37 folded values into the next claim (981-997).

**Level 1 (message 2^11 -> 2^8, 3 folds):**
- per fold s = 5: 10 DEEP evaluations + 2 fold coefficients = 12; total **36**.
- **Final message: all 256 words of m2 in the clear** (899-905); check `<weights, m2> = claim`.
- PoW (18 bits), **28 distinct positions** in [0, 2^16); each opened row has 8 lanes but only **7 are sent**
  (`final_rows`, 634-675: the lane with the first nonzero fold weight is reconstructed from m2), = **196** field
  elements; the verifier (and transcript) nevertheless has the full 8-lane row. Siblings 12..312 hashes; **28 salts**.

Totals of message-dependent F-symbols (matches `view_count`, mod.rs:143-163, = 1136, test-pinned):

| item | count |
|---|---:|
| header binding evaluations | 2 |
| level-0 DEEP (44) + fold coefficients (8) | 52 |
| level-1 pins | 2 |
| level-0 opened rows 37 x 16 | 592 |
| level-1 DEEP (30) + fold coefficients (6) | 36 |
| final message | 256 |
| level-1 opened rows 28 x 7 | 196 |
| **total** | **1136** |

Level 0-related: 2 + 52 + 592 = 646; level 1-related: 2 + 36 + 196 = 234; final 256. At least one F-linear
dependency exists among them (`<weights, m2> = claim`), and the target t itself is r-independent. Given D and the
challenges, every one of these symbols is an F-AFFINE function of r. So conditioned on (D, view-without-hashes),
r is (pseudo-)uniform on an affine subspace of dimension >= 2048 - 1136 = 912 (>= 913 with the dependency).
The designers' only explicit budget check is `view_count() <= PAD_WORDS` (mod.rs:132); no rank check on the
actual functionals exists in the code.

Non-field data revealed that depends on the message: R0, R1, the sibling hashes (27..746 digests), 65 salts,
and 18 grinding nonces (deterministic "first valid nonce" functions of the transcript state, transcript/mod.rs:124-135).

## 4. Linear relation of lower oracles to the first message

With fold challenges x_0..x_3 (level 0) and x_4..x_6 (level 1), and e = `equality_table(x_0..x_3)` in F^16
(e_l = prod_k (x_k if bit k of l else 1 + x_k); bit 0 of l <-> x_0; binary_field.rs:377-388):

- `m1[j] = sum_{l<16} e_l * m[16 j + l]`, j < 2048, i.e. `m1 = (I_2048 (x) e^T) m`. For j < 128, m1[j] is a combination of
  pads only; `m1[128..first_block/16] = 0`.
- Consistency checked by the verifier: `<row0(p), e> = sum_{i<2048} B_i(a_p) m1[i]` for the 37 opened p.
- Level-1 codeword: `row1(p')[lam'] = sum_{i<256} B_i(a_p') m1[8 i + lam'] = sum_{i<256} B_i(a_p') sum_{l<16} e_l m[128 i + 16 lam' + l]`,
  lam' < 8, p' < 2^16. As a function of r: an 8 x 2048 matrix `E'_p' (I (x) e^T) G` plus a D-constant.
- Final message: `m2[i] = sum_{l<128} e128_l m[128 i + l]`, e128 = `equality_table(x_0..x_6)`, i < 256: one combination
  of each 128-word block ("final-fold block"). m2[0..16] are combinations of pads only; m2[16..first_block/128] = 0
  (publicly); the remaining B words each mix 128 data words with 128 distinct-lane pads.
- `<row1(p'), eq(x_4..x_6)> = sum_{i<256} B_i(a_p') m2[i]` for the 28 opened p' (this is why one lane is omitted).
- `row1(0) = m1[0..8]` and `row0(0) = m[0..16] = r[0..16]` (pads in the clear if position 0 is sampled:
  probability 37/2^17 resp. 28/2^16 per proof).

Leaf-hash consequence for the research question: the sibling digests at level 0 are hashes (directly, or via
subtree roots) of `E_p G r + const(D)` for unopened p; at level 1 of `E'_p' (I (x) e^T) G r + const(D)`. With salts
they are hashes with a fresh pseudorandom 256-bit prefix; without salts they are deterministic functions of (r, D).

## 5. Observations relevant to "remove the salts" (not proofs)

1. Both trees are salted and both would need the argument; level 1 has only 8 symbols per leaf and its message
   m1 depends on fold challenges chosen after R0.
2. An unsalted leaf is hidden only if its 16 (8) functionals `E_p G` are not all inside the span W of the <= 1136
   revealed functionals (restricted to r). If at least one is outside W, the row is uniform on an affine space of
   F-dimension >= 1 given (view, D): >= 128 bits of min-entropy (modulo the PRG: r comes from a 256-bit seed).
   A polynomial-degree argument alone bounds the number of bad rows per lane by < 2048, not by zero; the code
   contains no check, so "no unopened row is determined by (view, D)" is a rank statement over the mixer seed and
   challenges that still has to be proved or verified computationally. This is the same kind of rank statement
   that docs/protocol.md s.10 says is open for the salted protocol.
3. Without salts the commitment root R0 is a deterministic function of m; hiding of R0 rests entirely on r
   (256 seed bits), and equal rows would give equal leaf digests (no position in the leaf preimage).
4. r is sampled from one 32-byte seed through BLAKE2Xs, so every entropy statement is computational
   (PRG/random-oracle), as it already is for the salts.
5. The pre-BEEP prover messages depend on r only through Fiat-Shamir challenges (see section 2), which makes a reduction of the form
   "unsalted view = salted view with digests replaced; distinguishable only by querying the hash on an unopened
   row" plausible, with loss about Q * (number of leaves) * 2^-128 * (per-row guessing bound), provided item 2 holds.
