# hyb-lean: machine check of the hybrid's composition (level-0 tree unsalted, level-1 tree salted)

Scope: Lean 4 v4.37.1 + Mathlib v4.37.1, project `/home/user/common/crates/hinoki/formal`.
Three new files, registered in `HinokiZK.lean` (three `import` lines appended); `README.md` got a
new section and two table/wording updates. No existing theorem was changed or removed. No Rust,
doc or model source touched. Nothing committed.

    HinokiZK/TwoTier.lean         (397 lines)  two-tier composition, averaging, in Q
    HinokiZK/Hybrid.lean          (751 lines)  leaf oracle with unsalted + salted leaves
    HinokiZK/HybridNumbers.lean   (323 lines)  arithmetic

Build: `export PATH=$HOME/.elan/bin:$PATH; cd crates/hinoki/formal; lake build`
-> `Build completed successfully (6703 jobs)`. Log: `/tmp/claude-0/s/819529963963/scratchpad/hyb/lean/build.log`.
Every `#print axioms` line of the three files shows exactly `[propext, Classical.choice, Quot.sound]`.
Audit (`hyb/lean/audit.lean`, `audit.log`): `Lean.collectAxioms` on all 83 constants of the
namespaces `HinokiZK.Hybrid`, `HinokiZK.TwoTier`, `HinokiZK.HybridNumbers`: no other axiom.
`grep -nw 'sorry\|admit\|axiom\|native_decide\|unsafe\|opaque' HinokiZK/*.lean` matches only nine
header comments ("no `sorry`").

Status words as in `target100.md`. LEAN = machine-checked statement, exactly as written below.

---------------------------------------------------------------------------------------------
## 1. What the Lean files establish, in one paragraph

LEAN: in a random-oracle model for the leaf hash alone, on one fixed public datum, if every hidden
unsalted leaf row has guessing probability at most `e0 x / M0` given the view, and the salts of the
hidden salted leaves are uniform on `Salt` and independent of everything else, then a `q`-query
adaptive distinguisher that receives all leaf digests separates the real digests from uniform ones
for the hidden leaves with advantage at most

    (q + |JS|) * ( Sum_x e0 x / M0 + n1 / |Salt| )  +  Pr[two hidden unsalted rows equal]  +  n1^2 / |Salt| ,

with NO hypothesis on the rows of the salted leaves. In the linear model of `Main.lean`
`e0 x / M0 = |F|^-dx(x)` whenever `dx x <= excess` (rank(view + row) - rank(view)).
LEAN: an abstract two-tier law: a per-public-datum bound `delta` outside a bad event `E` (for the
distinguisher and its complement) and `Pr_real[E] <= eps` give `|Pr_real[D] - Pr_sim[D]| <= delta + eps`.
LEAN: the arithmetic: at `d_x >= 2`, `|F| = 2^128`, `|Salt| = 2^256`, 131,035 + 65,508 hidden leaves,
the per-query coefficient is `196543 * 2^-256 < 2^-238.4`; the formula of Theorem L0+ (c) is below
`0.9138 * 2^-114 <= 2^-114.13` given the matching tails and `Pr[E_D]` as hypotheses.

NOT established by Lean: that Hinoki's level-0 rows have `d_x >= 2` outside an event of probability
2^-114.13 (Theorem L0+, paper); that the real prover fits the model; the pair clause; A4; the other
hops. Section 6 lists this precisely. So the hybrid's theorem is still a paper theorem whose
composition skeleton and numbers are now machine-checked.

---------------------------------------------------------------------------------------------
## 2. `HinokiZK/Hybrid.lean` (namespace `HinokiZK.Hybrid`)

### 2.1 Model

    Ω0      prover randomness other than the hidden salts (finite, uniform)
    Salt    salt space; hidden salts s : J1 -> Salt; coins Ω0 × (J1 -> Salt), counting measure
    z : Ω0 -> Z                view; `hview z (ω0, s) = z ω0` (independent of hidden salts)
    J0, X0 : Ω0 -> J0 -> Rows0  hidden unsalted leaves (level 0, class H)
    J1, X1 : Ω0 -> J1 -> Rows1  hidden salted leaves (level 1); X1 arbitrary
    JS, rec : JS -> Z -> Pre    simulable leaves (opened leaves, class-S level-0 rows)
    Pre := Rows0 ⊕ (Salt × Rows1)                    oracle domain
    hrows X0 X1 (ω0, s) = Sum.elim (fun x => inl (X0 ω0 x)) (fun j => inr (s j, X1 ω0 j))
    hnum Salt e0 M0     = Sum.elim (fun x => e0 x * |Salt|) (fun _ => M0)     numerators over M0 * |Salt|

Experiments are those of `LeafHiding.lean` (`realAcc`, `idealAccZ`, `realCount`, `idealCount`,
query trees `LeafHiding.Tree` with `DepthLE q`) or of `PositionBound.lean` (`Client`, `QueryBounded`).

Common hypothesis

    hg0 : ∀ x z0 σ, #{ω0 | z ω0 = z0 ∧ X0 ω0 x = σ} * M0 ≤ e0 x * #{ω0 | z ω0 = z0}.

### 2.2 Theorems (exact names; statements with `#S` = `(univ.filter S).card`)

    theorem card_salt_coord_mul_le (j : J1) (P : Ω0 → Prop) (c : Ω0 × (J1 → Salt) → Salt)
        (hc : ∀ ω0 s t, c (ω0, Function.update s j t) = c (ω0, s)) :
        #{ω : Ω0 × (J1 → Salt) | P ω.1 ∧ ω.2 j = c ω} * Fintype.card Salt ≤ #{ω | P ω.1}

    theorem hybrid_guess (z) (X0) (X1) (e0 : J0 → ℕ) (M0 : ℕ) (hg0)
        (i : J0 ⊕ J1) (z0 : Z) (σ : Pre Rows0 Salt Rows1) :
        #{ω | hview z ω = z0 ∧ hrows X0 X1 ω i = σ} * (M0 * Fintype.card Salt)
          ≤ hnum Salt e0 M0 i * #{ω | hview z ω = z0}

    theorem hybrid_hit_count (z) (X0) (X1) (e0) (M0) (hg0)
        (S : Z → Finset (Pre Rows0 Salt Rows1)) (q : ℕ) (hS : ∀ z0, (S z0).card ≤ q) :
        #{ω | ∃ i, hrows X0 X1 ω i ∈ S (hview z ω)} * (M0 * Fintype.card Salt)
          ≤ q * (Fintype.card Salt * (∑ x, e0 x) + Fintype.card J1 * M0) * Fintype.card (Ω0 × (J1 → Salt))

    theorem hybrid_adaptive_hit (z) (X0) (X1) (rec) (D) (e0) (M0 q) (hg0)
        (hq : ∀ z0 a b, (D z0 a b).DepthLE q) :
        (∑ ω, #{p : OCoins | ∃ i, hrows X0 X1 ω i ∈ LeafHiding.touched rec D (hview z ω) p}) * (M0 * |Salt|)
          ≤ (q + |JS|) * (|Salt| * (∑ x, e0 x) + |J1| * M0) * |Ω0 × (J1 → Salt)| * |OCoins|

    theorem hybrid_leaf_hiding (z) (X0) (X1) (rec) (D) (e0) (M0 q) (hg0) (hq) :
        ((M0 * |Salt| : ℕ) : ℤ) * |(realCount (hview z) (hrows X0 X1) rec D : ℤ) - (idealCount (hview z) rec D : ℤ)|
          ≤ (q + |JS|) * (|Salt| * (∑ x, e0 x) + |J1| * M0) * |Ω0 × (J1 → Salt)| * |OCoins|
            + (M0 * |Salt|) * collCount (hrows X0 X1) * |OCoins|

    theorem card_salt_collision_mul_le :
        #{ω : Ω0 × (J1 → Salt) | ∃ j j', j ≠ j' ∧ ω.2 j = ω.2 j'} * |Salt| ≤ |J1|^2 * |Ω0 × (J1 → Salt)|

    theorem hybrid_collCount_mul_le (X0) (X1) :
        collCount (hrows X0 X1) * |Salt|
          ≤ collCount X0 * |J1 → Salt| * |Salt| + |J1|^2 * |Ω0 × (J1 → Salt)|

    theorem hybrid_leaf_hiding_explicit (same hypotheses as hybrid_leaf_hiding) :
        (M0 * |Salt|) * |#real - #ideal|
          ≤ (q + |JS|) * (|Salt| * (∑ x, e0 x) + |J1| * M0) * |Ω0 × (J1 → Salt)| * |OCoins|
            + M0 * (collCount X0 * |J1 → Salt| * |Salt| + |J1|^2 * |Ω0 × (J1 → Salt)|) * |OCoins|

    theorem hybrid_leaf_hiding_explicit_of_injective (... ) (hinj : ∀ ω0, Function.Injective (X0 ω0)) :
        (M0 * |Salt|) * |#real - #ideal|
          ≤ ((q + |JS|) * (|Salt| * (∑ x, e0 x) + |J1| * M0) + M0 * |J1|^2) * |Ω0 × (J1 → Salt)| * |OCoins|

    theorem hybrid_position_bound {Q} [Fintype Q] (z) (X0) (X1)
        (enc : J0 ⊕ J1 → Pre Rows0 Salt Rows1 → Q) (henc : PositionBound.EncInj enc)
        (D : Z → (J0 ⊕ J1 → Dig) → PositionBound.Client Q Dig) (E0 M0 q : ℕ)
        (hg0 : ∀ x z0 σ, #{ω0 | z ω0 = z0 ∧ X0 ω0 x = σ} * M0 ≤ E0 * #{ω0 | z ω0 = z0})
        (hq : ∀ z0 u, (D z0 u).QueryBounded q) :
        |#realAcc - #idealAcc| * (M0 * |Salt|) ≤ q * max (E0 * |Salt|) M0 * |Coins|

    theorem linear_guess (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (ι : Dat → U) (Au : ∀ x : J0, U →ₗ[F] K x)
        (enc : ∀ x, K x → Rows0) (henc : ∀ x, Function.Injective (enc x)) (x : J0) {dx Dmax : ℕ}
        (hdx : dx ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G)) (hD : dx ≤ Dmax) (z0 : Dat × W) (σ : Rows0) :
        #{ω : Dat × E | Main.view G Vu ι ω = z0 ∧ enc x (Au x (Main.msg G ι ω)) = σ} * |F|^Dmax
          ≤ |F|^(Dmax - dx) * #{ω | Main.view G Vu ι ω = z0}

    theorem hybrid_leaf_hiding_linear (G) (Vu) (ι) (Au) (enc) (henc) (X1 : Dat × E → J1 → Rows1)
        (rec) (D) (dx : J0 → ℕ) (Dmax q : ℕ)
        (hdx : ∀ x, dx x ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G) ∧ dx x ≤ Dmax) (hq) :
        (|F|^Dmax * |Salt|) * |#real - #ideal|
          ≤ (q + |JS|) * (|Salt| * (∑ x, |F|^(Dmax - dx x)) + |J1| * |F|^Dmax) * N * |OCoins|
            + |F|^Dmax * (collCount (fun ω x => enc x (Au x (Main.msg G ι ω))) * |J1 → Salt| * |Salt| + |J1|^2 * N) * |OCoins|
        (N = |(Dat × E) × (J1 → Salt)|)

    theorem hybrid_leaf_hiding_pr [Nonempty Ω0] [Nonempty Salt] (z) (X0) (X1) (rec) (D) (e0) (M0 q)
        (hM0 : 0 < M0) (hg0) (hq) :
        |TwoTier.pr (fun c => LeafHiding.realAcc (hview z) (hrows X0 X1) rec D c.1 c.2 = true)
          - TwoTier.pr (fun c => LeafHiding.idealAccZ rec D (hview z c.1) c.2 = true)|
          ≤ ((q + |JS| : ℕ) : ℚ) * (((∑ x, e0 x : ℕ) : ℚ) / M0 + (|J1| : ℚ) / |Salt|)
            + TwoTier.pr (fun ω0 : Ω0 => ¬ Function.Injective (X0 ω0))
            + (|J1| : ℚ)^2 / |Salt|

Also `sum_hnum`, `card_filter_fst` (helpers).

### 2.3 Remarks on the statements (things a reader could get wrong)

* **The requested bound is proved in the sum form** `q * (n1/|Salt| + Sum_x |F|^-d_x)`
  (`hybrid_hit_count`, `hybrid_adaptive_hit`, `hybrid_leaf_hiding*`). A query point is either `inl`
  or `inr`, so the true per-query coefficient in this model is `max(Sum_x |F|^-d_x, n1/|Salt|)`;
  that sharper form is NOT proved (it would need a new hit-count lemma; `LeafHiding.hit_count`
  sums over all hidden indices). Numerically: 2^-238.4 proved against 2^-239.0.
* **No rank hypothesis on level 1.** `X1` is arbitrary, in particular it may be a function of the
  view. So in this model the level-1 alias rows (Proposition FL, d = 1 with probability >= 2^-65.7)
  cost nothing in the leaf hop of the hybrid: the bad event of the hybrid is a level-0 event only.
  This is the machine-checked content of "E_2 concerns the level-0 rows only" in `target100.md` 10.1(e).
* **The ideal game replaces the digests of ALL hidden leaves** (level-0 class H and all unopened
  level-1 leaves) by uniform values. Level-0 class-S rows and all opened leaves are in `JS`
  (recomputed from the view; they cost `|JS|` extra oracle points).
* **Pair clause.** With a position-free level-0 hash the term `collCount X0` (two hidden unsalted
  rows equal) stays explicit: `Pr[...]` in `hybrid_leaf_hiding_pr`. It is NOT bounded in Lean and
  has no paper bound. `hybrid_leaf_hiding_explicit_of_injective` removes it when the unsalted hidden
  preimages are distinct by construction, e.g. `Rows0 = index × row` (position-bound level-0 hash,
  level-1 hash left position-free and salted). `hybrid_position_bound` is the variant with every
  leaf hash position-bound and gives `q * max(E0/M0, 1/|Salt|)` = `q * 2^-256` at d >= 2.
* **Salt collisions** are counted with ordered pairs: `n1^2/|Salt|` (2^-224), not `C(n1,2)/|Salt|`.
* **Domain separation is assumed**, not proved: `Pre` is a disjoint sum. In the crate the salted
  leaf hasher has personalisation `HinokiA1`; an unsalted leaf hasher `HinokiL1` exists only under
  `#[cfg(test)]` (`commitment.rs` l.452-458, l.603). The hybrid is not implemented; if it reused
  one personalisation for both trees, the separation would have to come from the input length
  (256 bytes against 32 + 128), which this model does not express.
* **Independent uniform hidden salts are assumed.** In the crate all salts of a commitment are one
  keyed stream `suite::salts(seed)` (`commitment.rs` l.148, l.759-772): opened and unopened salts
  come from the same seed. The model is the state after the PRG / ideal-stream hop (eps_prg, or
  model (M) of `target100.md` 1.1); that hop is not formalised. It is the same hop as in the fully
  salted protocol.
* `linear_guess` is `Main.card_guess_mul_le` plus injective encoding and a common denominator; it
  does not need the leaf to be "class H" (`dx = 0` is allowed and then gives the trivial bound 1).
* Instances: the statements over `J0 ⊕ J1` and `Pre` use the decidability instances found by
  instance search; the proofs bridge to the classical instances of `LeafHiding`/`PositionBound`
  with `convert` / `card_bij`. No effect on the meaning (cardinalities).

---------------------------------------------------------------------------------------------
## 3. `HinokiZK/TwoTier.lean` (namespace `HinokiZK.TwoTier`)

`pr A := #{c | A c} / |α|` in ℚ for a finite coin type `α` (uniform probability). `α` = coins of
the real game, `β` = coins of the simulated game, `P` = finite type of public data.

    theorem pr_eq_card_div (A) [DecidablePred A] : pr A = #A / |α|
    theorem pr_nonneg, pr_le_one, pr_mono
    theorem pr_eq_add (A E) : pr A = pr (fun c => A c ∧ ¬ E c) + pr (fun c => A c ∧ E c)
    theorem pr_and_le (A E) : pr (fun c => A c ∧ E c) ≤ pr E
    theorem pr_not_and (A E) : pr (¬A ∧ ¬E) = pr (¬E) - pr (A ∧ ¬E)
    theorem pr_not (E) (hα : 0 < |α|) : pr (¬E) = 1 - pr E

    theorem two_tier (Dr Er : α → Prop) (Ds Es : β → Prop) (Δ : ℚ)
        (h : |pr (Dr ∧ ¬Er) - pr (Ds ∧ ¬Es)| ≤ Δ) :
        |pr Dr - pr Ds| ≤ Δ + max (pr Er) (pr Es)

    theorem two_tier_real (Dr Er) (Ds Es) (Δ) (hα : 0 < |α|) (hβ : 0 < |β|)
        (hD  : |pr (Dr ∧ ¬Er) - pr (Ds ∧ ¬Es)| ≤ Δ)
        (hnD : |pr (¬Dr ∧ ¬Er) - pr (¬Ds ∧ ¬Es)| ≤ Δ) :
        |pr Dr - pr Ds| ≤ Δ + pr Er

    theorem two_tier_real_le (... ) (hE : pr Er ≤ ε) : |pr Dr - pr Ds| ≤ Δ + ε

    theorem two_tier_conditional (Dr Er) (Ds Es) (Δ)
        (hD : |pr (Dr ∧ ¬Er) - pr (Ds ∧ ¬Es)| ≤ Δ) (h1 : |pr (¬Er) - pr (¬Es)| ≤ Δ)
        (hΔ : Δ < pr (¬Er)) :
        |pr (Dr ∧ ¬Er) / pr (¬Er) - pr (Ds ∧ ¬Es) / pr (¬Es)| ≤ 2 * Δ / pr (¬Er)

    theorem two_tier_conditional_le (... ) (hα) (hE : pr Er ≤ ε) (hε : Δ < 1 - ε) :
        |...| ≤ 2 * Δ / (1 - ε)

    theorem pr_and_good (A) (pub : α → P) (good : P → Prop) :
        pr (fun c => A c ∧ good (pub c)) = ∑ p ∈ univ.filter good, pr (fun c => A c ∧ pub c = p)

    theorem averaging (Dr) (Ds) (pubr : α → P) (pubs : β → P) (good : P → Prop) (δ : P → ℚ)
        (h : ∀ p, good p → |pr (Dr ∧ pubr = p) - pr (Ds ∧ pubs = p)| ≤ δ p * pr (pubr = p)) :
        |pr (Dr ∧ good ∘ pubr) - pr (Ds ∧ good ∘ pubs)| ≤ ∑ p ∈ univ.filter good, δ p * pr (pubr = p)

    theorem averaging_const (... ) (δ : ℚ) (hδ : 0 ≤ δ) (h : same with constant δ) :
        |pr (Dr ∧ good ∘ pubr) - pr (Ds ∧ good ∘ pubs)| ≤ δ

    theorem graded (Dr) (Ds) (pubr) (pubs) (E1 E2 : P → Prop) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
        (h : ∀ p, ¬E1 p → |pr (Dr ∧ pubr = p) - pr (Ds ∧ pubs = p)| ≤ (if E2 p then a else b) * pr (pubr = p)) :
        |pr (Dr ∧ ¬E1 ∘ pubr) - pr (Ds ∧ ¬E1 ∘ pubs)| ≤ a * pr (E2 ∘ pubr) + b

    theorem two_tier_composed (Dr) (Ds) (pubr) (pubs) (E : P → Prop) (δ ε : ℚ) (hδ : 0 ≤ δ) (hα) (hβ)
        (hD  : ∀ p, ¬E p → |pr (Dr ∧ pubr = p) - pr (Ds ∧ pubs = p)| ≤ δ * pr (pubr = p))
        (hnD : ∀ p, ¬E p → |pr (¬Dr ∧ pubr = p) - pr (¬Ds ∧ pubs = p)| ≤ δ * pr (pubr = p))
        (hE : pr (E ∘ pubr) ≤ ε) :
        |pr Dr - pr Ds| ≤ δ + ε

    theorem hybrid_composed (D2 : α → Prop) (D3 : β → Prop) (pubr) (pubs) (E) (g0 g4 e02 e34 δ ε : ℚ) (hδ) (hα) (hβ)
        (h02 : |g0 - pr D2| ≤ e02) (h34 : |pr D3 - g4| ≤ e34) (hD) (hnD) (hE) :
        |g0 - g4| ≤ e02 + (δ + ε) + e34

Remarks.

* `two_tier_real` is the composition step of Theorem 2T in the "law of total probability" form
  asked for. It needs the tier-2 bound for `D` and for the complement of `D` (Theorem 2T is stated
  for every distinguisher, so this is available), and then ONLY the honest-prover probability of the
  bad event enters. With the bound for `D` alone one gets `two_tier` (max of the two bad-event
  probabilities).
* `two_tier_conditional_le` gives `2Δ/(1 - ε)`, slightly better than the `2Δ/(1 - ε - Δ)` written in
  Theorem 2T; it uses the tier-2 bound for the trivial distinguisher (`h1`), as the paper does.
* `graded` is the arithmetic of Corollary G (per-datum coefficient `a` on E_2 \ E_1, `b` elsewhere).
* The hypothesis of `averaging` with `D = True` forces `|Pr_r[pub = p] - Pr_s[pub = p]| ≤ δ p Pr_r[pub = p]`:
  the public datum must have (nearly) the same law in both games on the good set. In the paper this
  holds because both games compute the public datum from the same transcript; not formalised.
* `hybrid_composed` only adds outer hops by the triangle inequality: `e02`, `e34` are numbers.

---------------------------------------------------------------------------------------------
## 4. `HinokiZK/HybridNumbers.lean` (namespace `HinokiZK.HybridNumbers`)

All by `norm_num` on explicit numerals unless stated. `Q j := 131035 * C(1192, j) / (2^128 - 1)^j`.

| theorem | statement |
|---|---|
| `salt_bytes` | `37 * 32 = 1184 ∧ 28 * 32 = 896 ∧ 65 * 32 = 2080 ∧ 2080 - 1184 = 896` |
| `unopened` | `2^17 - 37 = 131035 ∧ 2^16 - 28 = 65508 ∧ 131035 + 65508 = 196543` |
| `gamma_level0` | `131035 / (2^128)^2 < 1/2^239 ∧ 131035 / (2^128)^2 ≤ 1/2^238` |
| `gamma_salted` | `65508 / 2^256 < 1/2^240` |
| `gamma_hybrid` | `131035/(2^128)^2 + 65508/2^256 = 196543/2^256 ∧ 196543/2^256 < 1/2^238 ∧ 196543^5 ≤ 2^88` |
| `gamma_hybrid_cleared` | `(2^256 * (131035 * 1) + 65508 * (2^128)^2) * 2^238 < (2^128)^2 * 2^256` (shape of `hybrid_leaf_hiding`, `M0 = |F|^2`, `e0 = 1`) |
| `gamma_position_bound` | `max (1 * 2^256) ((2^128)^2) / ((2^128)^2 * 2^256) = 1/2^256` |
| `delta_salt` | `65508^2 / 2^256 < 1/2^224` |
| `constant_term` | `2237 + 65 = 2302 ∧ 2302 * 196543 / 2^256 < 1/2^227` |
| `leaf_term_at_2_128` | `(2^128 + 2302) * 196543 / 2^256 + 65508^2 / 2^256 < 1/2^110` |
| `challenge_count` | `14 + 7140 + 6540 + 39 + 15 + 18 + 1 + 1 = 13768`, the same with 6300 `= 13528`, `109 * 60 = 6540` |
| `challenge_term` | `13768^4 * 2^457 < (2^128 - 1)^4` (i.e. `13768/(2^128-1) < 2^-114.25`), same for 13528 |
| `ED_term` | `6*(4*61) + 5*(2*61) = 2074`; `(131035*2074 + 13*2^17 + 78)^100 * 2^9997 < 2^12800` (i.e. `< 2^-99.97`); `< 1/2^99` |
| `Q_one` | `(131035 * 1192)^50 * 2^5039 < (2^128 - 1)^50` (i.e. `Q_1 < 2^-100.78`) `∧ Q 1 ≤ 1/2^100` |
| `Q_nonneg`, `Q_le` | `0 ≤ Q j`; `2 ≤ j → Q j ≤ 1/2^219` (induction: `Q (k+1) ≤ Q k`, `Q 2 ≤ 2^-219`) |
| `exponent_brackets` | `9138^100 * 2^13 ≤ 10^400` (so `0.9138 * 2^-114 ≤ 2^-114.13`) `∧ 10^200 ≤ 5824^50 * 2^39` (so `2^-117.78 ≤ 0.5824 * 2^-117`) |
| `tier1_total` | see below |
| `tier1_total_2560` | the 13,528 variant with `p 14 ≤ 2^-190`, `p 11 ≤ 2^-146`, `pED ≤ 1`: `< 13528/(2^128-1) + 2^-140 < 2^-114` |
| `hybrid_total_at_2_100` | `0.9138/2^114 + (2^100 + 2302) * 196543 / 2^256 + 65508^2/2^256 < 1/2^114` |

    theorem tier1_total (p : ℕ → ℚ) (pED : ℚ)
        (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1)
        (h14 : p 14 ≤ 5824 / 10000 / 2^117) (h13 : p 13 ≤ 1 / 2^108)
        (h11 : p 11 ≤ 1 / 2^89) (h10 : p 10 ≤ 1 / 2^61)
        (_hED0 : 0 ≤ pED) (hED : pED ≤ 1 / 2^99) :
        13768 / (2^128 - 1)
            + (1 + 1 / 2^37) * (p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j
                + pED * p 11 + ∑ j ∈ Ico 1 12, p (11 - j) * Q j)
          < 9138 / 10000 / 2^114
        ∧ 9138 / 10000 / 2^114 < 1 / 2^100

This is the displayed formula of Theorem L0+ (`target100.md` section 4, with the factor 1 + 2^-37;
`t100-lvl0.md` 6.1 (c) has 1 + 2^-38, which is smaller). The inputs `p_t` are hypotheses:
`p_14 = 2^-117.78`, `p_13 = 2^-108.20`, `p_11 = 2^-89.32` are the values of the notes (float64 union
bounds, three implementations, not an exact certificate); `p 10 ≤ 2^-61` follows from the note's
`p_8 = 2^-61.92` only through monotonicity of the tail event in `t` (deficiency >= 10 implies >= 8),
which is true for the probabilities but is an extra reading of the table; `pED ≤ 2^-99` is implied by
`ED_term` GIVEN the paper statement that `Pr[E_D]` is at most that expression. `p 0` may be 1.

Independent recomputation of every numeral in Python exact rationals:
`/tmp/claude-0/s/819529963963/scratchpad/hyb/lean/nums.py`, `nums.log` (log2 values: 13768/(2^128-1)
= -114.2510; E_D expression = -99.9732; Q_1 = -100.7812; Q_2 = -219.5633; total of `tier1_total` at
the hypothesis bounds = -114.1311; 13528 variant = -114.2763).

---------------------------------------------------------------------------------------------
## 5. How the pieces are meant to compose (paper; which step is LEAN)

Hybrid theorem, intended statement (NOT a Lean theorem as a whole). Hypotheses (M), A2, A3-read, A4
of `target100.md` 1.1, position-bound or position-free level-0 leaf hash, salts kept on level 1.
E_2^0(omega) := some unopened level-0 row is not class S and has d_x <= 1.

    (tier 1)  Pr_real[E_2^0] <= 2^-114.13 + eps_coll                      paper: Theorem L0+, Proposition IND
                                                                           LEAN: arithmetic only (`tier1_total`)
    (tier 2)  for omega outside E_2^0, the leaf hop costs
              (Q_L + n_S + 65) (n_H0 2^-256 + n_1 2^-256) + delta_0 + n_1^2 2^-256
                                                                           LEAN: `hybrid_leaf_hiding_linear`, `_pr`
                                                                                 (one datum; delta_0 explicit)
              or, level-0 hash position-bound: the same without delta_0     LEAN: `hybrid_leaf_hiding_explicit_of_injective`
              or, all leaf hashes position-bound: q * 2^-256                LEAN: `hybrid_position_bound`
    (average) per-datum bound -> bound joint with not E_2^0                 LEAN: `averaging_const` (abstract)
    (compose) |Pr_real[D] - Pr_sim[D]| <= Delta + Pr_real[E_2^0]            LEAN: `two_tier_real`, `two_tier_composed`
    (other hops) eps_int (A4), eps_fs, eps_prg, eps_coll                     paper; enter `hybrid_composed` as numbers

What links them and is NOT machine-checked: see section 6, items 4 and 5.

---------------------------------------------------------------------------------------------
## 6. What the Lean theorems do NOT cover (precise)

1. **The rank theorems.** No Lean statement says anything about Hinoki's row and view matrices.
   `d_x >= 2` enters as the hypothesis `hdx` (`dx x ≤ excess ...`) of `hybrid_leaf_hiding_linear`, or
   `hg0` of the abstract theorems. Theorem L0+ (Lemma P, Theorem R+, Lemma T, Proposition C, Lemma
   5.1, Lemma 5.2, Theorem F, the matching lemma, the E_D bound) is paper only. In `TwoTier.lean`
   its conclusion is the hypothesis `hE : pr (E ∘ pubr) ≤ ε`.
2. **The inputs of the arithmetic.** The counts 13,768 (= 14 + 7,140 + 6,540 + 39 + 15 + 18 + 1 + 1),
   131,035, 1,192, 2,074, 2,237 and the tails `p_t` are inputs. `tier1_total` proves the final
   inequality from them; the `p_t` are floating-point sums in the notes.
3. **The ROM modelling.** (a) leaf hash = uniform random function on `Rows0 ⊕ (Salt × Rows1)`; one
   oracle only (no node hash, no transcript hash, no XOF); (b) hidden salts uniform, independent of
   `Ω0`, absent from the view; (c) domain separation of the two leaf kinds; (d) prover coins `Ω0`
   uniform given the public datum, pads entering linearly (`Main` model); (e) deterministic
   distinguishers with a worst-case query bound. Proposition IND, Lemma LS/U/DI, Lemma K are not
   formalised.
4. **The instantiation of the per-datum hypothesis.** `TwoTier.averaging*` assumes
   `|Pr_r[D ∧ pub = p] - Pr_s[D ∧ pub = p]| ≤ δ Pr_r[pub = p]`. That this follows from
   `Hybrid.hybrid_leaf_hiding_pr` applied to the game conditioned on `pub = p` (uniform conditional
   coins, same law of `pub` in both games, class split a function of `pub`) is a paper step
   (document section on hop G_2 -> G_3, step (c); `t100-indep.md` 7.3).
5. **The pair clause.** `Pr[two hidden unsalted rows equal]` is an explicit term for a position-free
   level-0 hash. OPEN on paper (no bound on pair rank), not addressed in Lean. Only the
   position-bound variants are free of it.
6. **A4** (clear-view ZK), **eps_fs** (Fiat-Shamir resampling, Lemma K), **eps_prg**, **eps_coll**,
   Merkle nodes as post-processing, several proofs under one oracle.
7. **Interaction of the level-1 salts with the rest of the protocol** beyond the leaf oracle (e.g.
   whether salts or the salt seed enter any transcript or any other hash) is not modelled: the Lean
   model has the salts only inside salted leaf preimages. This is a question about the code/paper.
8. The sharper per-query coefficient `max(Sum_x |F|^-d_x, n1/|Salt|)` (section 2.3).

---------------------------------------------------------------------------------------------
## 7. Files

    /home/user/common/crates/hinoki/formal/HinokiZK/TwoTier.lean         new
    /home/user/common/crates/hinoki/formal/HinokiZK/Hybrid.lean          new
    /home/user/common/crates/hinoki/formal/HinokiZK/HybridNumbers.lean   new
    /home/user/common/crates/hinoki/formal/HinokiZK.lean                 three imports appended
    /home/user/common/crates/hinoki/formal/README.md                     layout table (+3 rows), new section
                                                                         "Hybrid: level-0 tree unsalted, level-1 tree salted",
                                                                         "nine modules" -> "twelve", "seven header comments" -> "nine"
    /tmp/claude-0/s/819529963963/scratchpad/hyb/lean/build.log           full `lake build` output
    /tmp/claude-0/s/819529963963/scratchpad/hyb/lean/audit.lean, audit.log   axiom audit (83 constants)
    /tmp/claude-0/s/819529963963/scratchpad/hyb/lean/nums.py, nums.log   exact-rational recomputation of the numerals
