# hall-lean-rt: Lean formalisation of the abstract cores of Theorems R and T

File: /home/user/common/crates/hinoki/formal/HinokiZK/GenericRank.lean (about 625 lines), imported from
HinokiZK.lean. `lake build` succeeds (6697 jobs). No sorry/admit/axiom/native_decide; all 15
`#print axioms` lines show exactly [propext, Classical.choice, Quot.sound]. README.md updated
(layout table, new theorem-map section, machine-checked / not-checked lists, modelling notes).

This does NOT bound Pr[not Hall] and does not touch hypothesis A5. It machine-checks the two
tools every proof attempt of the Hall condition uses.

## Model
sigma = mixed positions (one scale variable X p each), n = pads, pi : sigma -> n.
padMatrix PhiP PhiM pi i j = C (PhiP i j) + Sum_{p : pi p = j} X p * C (PhiM i p).
Matches compact_mask.rs (read): message[pos] = word + scale * message[pad], one pad per mixed
position, scale nonzero; the reweighting does result[pad] += scale * weights[pos].
genericRank M = rank of M over FractionRing (MvPolynomial sigma F).

## Theorems (namespace HinokiZK)
(a) Transversal lower bound = step (ii) of Theorem T = Lemma L
- det_add_smul_columns (any commutative ring): det[A_j + u_j B_j] = Sum_T (Prod_{j in T} u_j) det[B_j if j in T else A_j].
- coeff_det_optionX: t : k -> Option sigma injective on its `some` values; column j is
  A_j + X p B_j if t j = some p, A_j if none. Coefficient of Prod_{t j = some p} X p in det equals
  det[B_j if (t j).isSome else A_j]. det_optionX_ne_zero is the corollary.
- transversal_minor_ne_zero: rows f, injective pads g, t c = none (pad coordinate g c) or some p
  with pi p = g c; if det(transversalMatrix) != 0 then det((padMatrix).submatrix f g) != 0.
  Proof as in the note: the algebra hom that sets the unchosen scales to 0, then the coefficient.
- transversal_le_genericRank: k <= genericRank (padMatrix ...).
(b) Counting core of Theorem R
- card_eval_eq_zero_grid_le: S finite subset of a field, p != 0: #zeros in S^sigma <= totalDegree p * |S|^(|sigma|-1).
- card_rank_lt_grid_le: entries of total degree <= 1 and a nonzero k x k polynomial minor:
  #{theta in S^sigma : rank M(theta) < k} <= k * |S|^(|sigma|-1).
- card_rank_lt_univ_le (S = F): k * |F|^(|sigma|-1).
- card_rank_lt_units_le (all coordinates nonzero): k * (|F|-1)^(|sigma|-1), i.e. fraction k/(|F|-1).
  card_rank_lt_units_le': the cruder k * |F|^(|sigma|-1) asked for in the task.
- card_rank_lt_genericRank_le: same with k = genericRank M.
- card_excess_lt_le: #{theta in S^sigma : rank V'(theta) + genericRank V < genericRank V' + rank V(theta)}
  <= genericRank V' * |S|^(|sigma|-1). (d_x(s) >= d_x^gen outside E_x.) Only V' needs degree <= 1.
- rank_eval_ext_le_of_generic_eq: gen-S step.
- transversal_card_rank_lt_le: (a)+(b) for padMatrix.
(c) Specialisation
- exists_minor_ne_zero / le_rank_of_minor_ne_zero: rank >= r iff a nonzero r x r minor (over a field).
- rank_map_eval_le_genericRank: rank (M.map (eval theta)) <= genericRank M for all theta.
- le_genericRank_of_minor_ne_zero, exists_minor_ne_zero_of_le_genericRank.

## Remarks on the statements
- Task text asked for the bound k * |F|^(n-1) on (F*)^n. That count is true but is not the
  probability statement Theorem R uses: the fraction of (F*)^n is k/(|F|-1), which needs the
  bound k * (|F|-1)^(n-1). Both are proved; the sharp one is card_rank_lt_units_le.
- Degree: with entries of degree <= 1 the minor has degree <= k (via RankGeneric.totalDegree_det_le).
  The note's "2048" is k <= number of pads; that k <= 2048 for Hinoki is not in Lean.
- genericRank uses the fraction field; equivalent to "largest nonzero polynomial minor" by the two
  lemmas in (c).

## Not formalised (gaps)
- Pr_omega[not Hall]; anything about beta, classes H/S/B, the data columns.
- Theorem T steps (i) (upper bound via T(I)), (iii) Rado, (iv); tight sets; Theorem C; Prop F.
- Union bound over rows of Theorem R (finite sum of card_rank_lt_grid_le / card_excess_lt_le).
- That the Hinoki view matrix is an instance of padMatrix (scale-free functionals). The
  fold-coefficient rows depend on the scales through gamma_0 q and are not of this form;
  card_rank_lt_grid_le still applies to them if entries have degree <= 1 in (s, gamma_0), which
  is the note's "2062" variant and is not checked here.
- No numerical experiments were run in this task (pure formalisation).

## Mathlib API notes (v4.37.1 pin)
- `p.coeff m` is AddMonoidAlgebra.coeff (argument order poly first); no `coeff_mul_C`, use
  mul_comm + coeff_C_mul. `Finsupp.finsetSum_apply` deprecated; used map_sum with
  FunLike.evalAddMonoidHom. `Submodule.exists_fun_fin_finrank_span_eq`,
  `Matrix.finrank_span_range_row`, `Matrix.linearIndependent_row_iff_isUnit`.
