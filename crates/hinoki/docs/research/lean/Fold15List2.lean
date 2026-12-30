/-
Fold15List2 • Lean 4.24.0 • Std only • imports Fold15Switch
Run  LEAN_PATH=<dir of the compiled modules> lean -DwarningAsError=true Fold15List2.lean

The second BEEP level's list bound, which `Fold15Switch` takes as the
hypothesis "a list `cs` of at most 2^9 messages fixed before the pins"
(issue 1433).

Proved
* `johnsonP`. A Johnson bound with its constants as variables: `n` rows,
  agreement at least `A` for each member, at most `o` rows shared by two
  members, and a certificate `(c, k)` with `c m ≤ k + m (m - 1)` for
  every `m` and `n k + (Lmax + 1) Lmax o < c (Lmax + 1) A`. Then the
  list has at most `Lmax` members. Same counting as the base file's
  `johnson` (incidences, `overlapTotal`, a convex lower bound), proved
  once.
* `tangentAt`, `secantAt`. The two certificates: the tangent at an
  integer `t0` (`c = 2 t0 - 1`, `k = t0^2`) and the secant through `t0`
  and `t0 + 1` (`c = 2 t0`, `k = t0 (t0 + 1)`).
* `firstLevel`. The base file's bound as an instance: 524,288 rows,
  agreement 57,886, overlap 6,383, list 6,340, tangent at 700. It is an
  instance at the fixture's numbers whichever `Fold15` is imported.
* `laneWitnessD`, `laneListP`. The base file's lane lemmas for any lane
  degree `D`: two different messages of `D W` coefficients in `W` lanes
  differ in a lane, whose difference is a nonzero polynomial of degree
  below `D`, so they share at most `D - 1` rows of any word.
* `list2Cap`, `list2Small`. The second level's list (`list2`: the
  messages whose rows in the second code agree with the word under the
  new root on at least `A2` rows) has at most `L2` members, for any
  `Level2` certificate, and at most 2^9 for the two below.
* `fixture2`, `key2`. The certificates at the fixture (lane degree 399,
  agreement 7,360, list 455) and at the 5×5 key on main (394, 7,315,
  454). Neither has an integer tangent; both use the secant through 25
  and 26, with margins 34,160 and 37,440.
* `maskedList2Cap`. The same bound when agreement is counted only on the
  rows a root fixes (`defined r && …`): the masked agreement of a member
  is still at least `A2` on real rows, and two members share no more
  masked rows than rows. So the bound needs no completion of the word.
* `switchWithList`. `Fold15Switch.switchAfterLastFold` with `cs` the
  second level's list and no hypothesis on its size.

Constants, recomputed with exact integers as `johnson` in
crates/hinoki/src/pcs/beep/mod.rs computes them
(`a = ceil(sqrt(n d)) + ceil(n / 2^slack)`, `o = d - 1`,
`L = floor(n (a - o) / (a^2 - n o))`), second level of the 5×5 payment,
131,072 rows, 16 lanes, slack 2^-10:

                       lane degree   agreement   overlap   list
  fixture (98,975 w.)      399         7,360       398      455
  key on main              394         7,315       393      454

They agree with the figures in `Fold15Switch`'s header. The lane degree
is the first level's lane degree over 16 (6,384 / 16 and 6,304 / 16), so
a second-level message is the one-lane message the first level ends
with: `N = D2 * 16`.

Not proved here
* Anything about the second level's folds, queries or final check.
* That the Rust's second code is `encodedD` (the same novel-basis
  evaluation as the first code, with 9 normalizers and 16 lanes).

Second level's fold work, for the record (arithmetic, not proved, and
no raise is argued for the second level anywhere): the inequality
`k (s + 1) ≤ n - A + 1` of the first level, with 27 queries, 111 query
bits and the `2 L` allowance kept.

                 work today   largest raise keeping   bits at that   rows a fold
                              27 queries (a fold)        raise       for 12 bits
  fixture            17               59                  12             38
  key on main        17               70                  12             38

(At the largest raise the successful challenges are at most 2,061 and
1,743, and with `2 L` 2,971 and 2,651. Eleven bits would need 108 rows a
fold, which neither size has.)
-/
import Fold15Switch

namespace Fold15List2
open Fold15 Adaptive AgreementLoss

section Johnson
variable {A B : Type}

/-- `2 t m ≤ t^2 + m^2`. -/
theorem twoProducts (t m : Nat) : 2*t*m ≤ t*t + m*m := by
  rcases Nat.le_total m t with le|le
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have e1 : 2*(m+d)*m = 2*(m*m) + 2*(d*m) := by
      rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_add]
    have e2 : (m+d)*(m+d) = m*m + 2*(d*m) + d*d := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm m d]
      omega
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have e1 : 2*t*(t+d) = 2*(t*t) + 2*(t*d) := by
      rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_add]
    have e2 : (t+d)*(t+d) = t*t + 2*(t*d) + d*d := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm d t]
      omega
    omega

theorem pairsAdd (m : Nat) : twicePairs m + m = m*m := by
  unfold twicePairs
  cases m with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel,← Nat.mul_succ]

/-- The tangent of `m (m - 1)` at the integer `t0`. -/
theorem tangentAt (t0 m : Nat) : (2*t0-1)*m ≤ t0*t0 + twicePairs m := by
  have a := twoProducts t0 m
  have b := pairsAdd m
  cases t0 with
  | zero => simp
  | succ t =>
    have e : (2*(t+1)-1)*m + m = 2*(t+1)*m := by
      rw [← Nat.succ_mul]
      congr 1
    omega

/-- The secant of `m (m - 1)` through the integers `t0` and `t0 + 1`. -/
theorem secantAt (t0 m : Nat) : 2*t0*m ≤ t0*(t0+1) + twicePairs m := by
  have b := pairsAdd m
  rcases Nat.lt_or_ge t0 m with lt|ge
  · -- m = t0 + 1 + e
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show t0+1 ≤ m from lt)
    have e1 : 2*t0*(t0+1+e) = 2*(t0*t0) + 2*t0 + 2*(t0*e) := by
      rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
      omega
    have e2 : (t0+1+e)*(t0+1+e) = t0*t0 + 2*t0 + 1 + 2*(t0*e) + 2*e + e*e := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm e t0]
      omega
    have e3 : t0*(t0+1) = t0*t0 + t0 := by rw [Nat.mul_add,Nat.mul_one]
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
    have e1 : 2*(m+d)*m = 2*(m*m) + 2*(d*m) := by
      rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_add]
    have e3 : (m+d)*(m+d+1) = m*m + 2*(d*m) + d*d + m + d := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm m d]
      omega
    omega

/-- The base file's `overlapTotal` for any bound `o` on the rows two
members share. -/
theorem overlapTotalP (o : Nat) (cs : List A) (rs : List B) (hit : A → B → Bool)
    (nd : cs.Nodup)
    (overlap : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d →
      sumN rs (fun r => bit (hit c r && hit d r)) ≤ o) :
    sumN rs (fun r => twicePairs (mult cs hit r)) ≤ twicePairs cs.length * o := by
  induction cs with
  | nil => simpa [mult,twicePairs,sumN] using (capN rs (fun _ => 0) 0 (by simp))
  | cons c cs ih =>
    obtain ⟨nc,nd'⟩ := List.nodup_cons.mp nd
    have prev := ih nd' (fun u hu v hv => overlap u (by simp [hu]) v (by simp [hv]))
    let both := fun r d => bit (hit c r && hit d r)
    have h : sumN rs (fun r => sumN cs (both r)) ≤ cs.length * o := by
      rw [swapN]
      apply capN
      intro d hd
      exact overlap c (by simp) d (by simp [hd]) (fun e => nc (e.symm ▸ hd))
    have e : (fun r => twicePairs (mult (c::cs) hit r)) =
        fun r => twicePairs (mult cs hit r) + 2 * sumN cs (both r) := by
      funext r
      change twicePairs (bit (hit c r) + mult cs hit r) = _
      cases eq : hit c r with
      | false =>
        have z := capN cs (both r) 0 (by simp [both,eq,bit])
        simp [bit] at *
        omega
      | true =>
        have m : sumN cs (both r) = mult cs hit r := by simp [both,eq,mult]
        rw [m,show bit true = 1 from rfl,Nat.add_comm,nextPairs]
    rw [e,addN,scaleN,List.length_cons,nextPairs,Nat.add_mul,Nat.mul_assoc]
    have h2 := Nat.mul_le_mul_left 2 h
    omega

/-- Johnson's bound with its constants as variables. `conv` and `side`
are the numeric certificate: a line under `m (m - 1)` that `Lmax + 1`
members of agreement `A` and pairwise overlap `o` would cross. -/
theorem johnsonP (n A' o Lmax c k : Nat)
    (conv : ∀ m, c*m ≤ k + twicePairs m)
    (side : n*k + twicePairs (Lmax+1) * o < c*((Lmax+1)*A'))
    (cs : List A) (rs : List B) (nr : rs.length = n)
    (hit : A → B → Bool) (nd : cs.Nodup)
    (near : ∀ c ∈ cs, A' ≤ sumN rs (fun r => bit (hit c r)))
    (overlap : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d →
      sumN rs (fun r => bit (hit c r && hit d r)) ≤ o) : cs.length ≤ Lmax := by
  apply Nat.le_of_not_gt
  intro big
  let ds := cs.take (Lmax+1)
  have len : ds.length = Lmax+1 := by
    simp [ds,Nat.min_eq_left (show Lmax+1 ≤ cs.length by omega)]
  have sub : ds ⊆ cs := List.take_subset _ _
  have b := overlapTotalP o ds rs hit (nd.take)
    (fun c hc d hd => overlap c (sub hc) d (sub hd))
  have lower := floorN ds (fun c => sumN rs (fun r => bit (hit c r))) A'
    (fun c hc => near c (sub hc))
  rw [swapN,len] at lower
  change (Lmax+1)*A' ≤ sumN rs (mult ds hit) at lower
  have t := leN rs (fun r => c * mult ds hit r)
    (fun r => k + twicePairs (mult ds hit r)) (fun r _ => conv _)
  rw [scaleN,addN] at t
  have cap := capN rs (fun _ => k) k (by simp)
  rw [nr] at cap
  rw [len] at b
  have low := Nat.mul_le_mul_left c lower
  omega

/-- The first level's bound at the fixture as an instance: the tangent
at 700, with margin 18,254. -/
theorem firstLevel (cs : List A) (rs : List B) (nr : rs.length = 524288)
    (hit : A → B → Bool) (nd : cs.Nodup)
    (near : ∀ c ∈ cs, 57886 ≤ sumN rs (fun r => bit (hit c r)))
    (overlap : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d →
      sumN rs (fun r => bit (hit c r && hit d r)) ≤ 6383) : cs.length ≤ 6340 :=
  johnsonP 524288 57886 6383 6340 1399 490000
    (fun m => by have h := tangentAt 700 m; omega) (by decide) cs rs nr hit nd near overlap
#print axioms johnsonP
#print axioms firstLevel
end Johnson

section Lanes
open Lean.Grind
variable {A K : Type} [Field K] [IsCharP K 2]

/-- The base file's `laneVec` for a lane of `D` coefficients: coefficient
`i` of lane `l` is word `i * W + l` of the message. -/
def laneVecD (D N W : Nat) (v : Fin N → K) (l : Fin W) (i : Fin D) : K :=
  if h : i.val*W+l.val < N then v ⟨_,h⟩ else 0

/-- A row of a code of `W` lanes of degree below `D`: the lane values at
the row's point, in the novel basis with normalizers `cs`. -/
def encodedD (D N W : Nat) (cs : List K) (v : Fin N → K) (r : K) (l : Fin W) :=
  dot (laneVecD D N W v l) (scalar D cs 1 r) (List.finRange D)

omit [IsCharP K 2] in
theorem laneDiffD (D N W : Nat) (size : N = D*W) (pos : 0 < W)
    (u v : Fin N → K) (ne : u ≠ v) :
    ∃ l : Fin W, laneVecD D N W u l ≠ laneVecD D N W v l := by
  apply Classical.byContradiction
  intro none
  apply ne
  funext i
  let l : Fin W := ⟨i.val % W, Nat.mod_lt _ pos⟩
  let j : Fin D := ⟨i.val/W, (Nat.div_lt_iff_lt_mul pos).mpr (by rw [←size]; exact i.isLt)⟩
  have e : j.val * W + l.val = i.val := by
    change i.val/W * W + i.val%W = i.val
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have he : laneVecD D N W u l = laneVecD D N W v l :=
    Classical.byContradiction fun h => none ⟨l,h⟩
  have equal := congrFun he j
  simpa [laneVecD,e] using equal

/-- Two different messages differ in a lane. If both agree with one
received row, that lane's difference, a nonzero polynomial of degree
below `D`, vanishes at the row's point. -/
theorem laneWitnessD (D N W : Nat) (size : N = D*W) (pos : 0 < W)
    (cs : List K) (nz : ∀ c ∈ cs, c ≠ 0) (fits : D ≤ 2^cs.length) (small : D-1 < q)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (received : K → Fin W → K) (u v : Fin N → K) (ne : u ≠ v) :
    ∃ p : K → K, Deg (D-1) p ∧ (∃ z, p z ≠ 0) ∧ ∀ r,
      encodedD D N W cs u r = received r → encodedD D N W cs v r = received r → p r = 0 := by
  obtain ⟨l,diff⟩ := laneDiffD D N W size pos u v ne
  obtain ⟨degree,nzEval⟩ := scalarPoly D 1 (D-1) cs nz (by decide)
    (by intro i hi; rw [Nat.div_one]; omega) (by omega) small
    dom nd sz _ _ diff
  refine ⟨fun r => encodedD D N W cs u r l - encodedD D N W cs v r l,degree,nzEval,?_⟩
  intro r hu hv
  dsimp only
  rw [hu,hv]
  grind

/-- The base file's `laneList` with the constants of `johnsonP`. -/
theorem laneListP (n A' o Lmax c k : Nat)
    (conv : ∀ m, c*m ≤ k + twicePairs m)
    (side : n*k + twicePairs (Lmax+1) * o < c*((Lmax+1)*A'))
    (cs : List A) (rs : List K) (nr : rs.length = n)
    (nd : rs.Nodup) (hit : A → K → Bool) (distinct : cs.Nodup)
    (near : ∀ c ∈ cs, A' ≤ sumN rs (fun r => bit (hit c r)))
    (lane : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → ∃ p : K → K,
      Deg o p ∧ (∃ z, p z ≠ 0) ∧ ∀ r ∈ rs, hit c r = true → hit d r = true → p r = 0) :
    cs.length ≤ Lmax := by
  apply johnsonP n A' o Lmax c k conv side cs rs nr hit distinct near
  intro c hc d hd ne
  obtain ⟨p,degree,nz,zero⟩ := lane c hc d hd ne
  rw [countFilter]
  apply rootCount _ p degree nz _ (nd.filter _)
  intro r hr
  obtain ⟨mem,both⟩ := List.mem_filter.mp hr
  rw [Bool.and_eq_true] at both
  obtain ⟨x,y⟩ := both
  exact zero r mem x y
#print axioms laneWitnessD
#print axioms laneListP
end Lanes

section Level2
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

/-- The numeric certificate of a second level: `n2` rows, lane degree
`D2`, agreement `A2`, list bound `L2`, and a line `c m - k` under
`m (m - 1)` that `L2 + 1` members would cross. -/
structure Level2 (n2 D2 A2 L2 c k : Nat) : Prop where
  conv : ∀ m, c*m ≤ k + twicePairs m
  side : n2*k + twicePairs (L2+1) * (D2-1) < c*((L2+1)*A2)
  small : D2-1 < q

/-- The fixture of issue 1433 (98,975 occupied words): 131,072 rows, lane
degree 399, agreement 7,360, list 455. No integer tangent has a positive
margin (best -17,552, at 26). The secant through 25 and 26 leaves
34,160. -/
theorem fixture2 : Level2 131072 399 7360 455 50 650 :=
  ⟨fun m => by have h := secantAt 25 m; omega, by decide, by decide⟩

/-- The 5×5 payment key on main (lane degree 6,304 at the first level):
lane degree 394, agreement 7,315, list 454. Again the secant through 25
and 26, with margin 37,440 (best tangent -14,085, at 25). -/
theorem key2 : Level2 131072 394 7315 454 50 650 :=
  ⟨fun m => by have h := secantAt 25 m; omega, by decide, by decide⟩

/-- Message `u` agrees with the word under the second root at row `r`:
its sixteen lane values there are the received ones. -/
noncomputable def near2 (D2 N : Nat) (code2 : List K) (recv2 : K → Fin 16 → K)
    (u : Fin N → K) (r : K) : Bool :=
  same (encodedD D2 N 16 code2 u r) (recv2 r)

/-- The second level's list: the messages within its agreement `A2` of
the word under the new root. A function of that word, the code and the
message universe, so it is fixed before the pins. -/
noncomputable def list2 (D2 N A2 : Nat) (code2 : List K) (recv2 : K → Fin 16 → K)
    (messages : List (Fin N → K)) (rs2 : List K) : List (Fin N → K) :=
  messages.filter (fun u => decide (A2 ≤ sumN rs2 (fun r => bit (near2 D2 N code2 recv2 u r))))

/-- The second level's list has at most `L2` members. -/
theorem list2Cap {n2 D2 A2 L2 c k : Nat} (cert : Level2 n2 D2 A2 L2 c k)
    (N : Nat) (size : N = D2*16)
    (code2 : List K) (nz : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (messages : List (Fin N → K)) (uniq : messages.Nodup)
    (rs2 : List K) (nr : rs2.length = n2) (dr : rs2.Nodup)
    (recv2 : K → Fin 16 → K) :
    (list2 D2 N A2 code2 recv2 messages rs2).length ≤ L2 := by
  apply laneListP n2 A2 (D2-1) L2 c k cert.conv cert.side _ rs2 nr dr
    (near2 D2 N code2 recv2) (uniq.filter _)
  · intro u hu
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  · intro u _ v _ ne
    obtain ⟨p,degree,nzp,zero⟩ := laneWitnessD D2 N 16 size (by decide) code2 nz fits
      cert.small dom nd sz recv2 u v ne
    exact ⟨p,degree,nzp,fun r _ hu hv => zero r ((eqSame _ _).mp hu) ((eqSame _ _).mp hv)⟩

/-- At the two sizes the list fits the 2^9 that `Fold15Switch` asks. -/
theorem list2Small {n2 D2 A2 L2 c k : Nat} (cert : Level2 n2 D2 A2 L2 c k) (le : L2 ≤ 2^9)
    (N : Nat) (size : N = D2*16)
    (code2 : List K) (nz : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (messages : List (Fin N → K)) (uniq : messages.Nodup)
    (rs2 : List K) (nr : rs2.length = n2) (dr : rs2.Nodup)
    (recv2 : K → Fin 16 → K) :
    (list2 D2 N A2 code2 recv2 messages rs2).length ≤ 2^9 :=
  Nat.le_trans (list2Cap cert N size code2 nz fits dom nd sz messages uniq rs2 nr dr recv2) le

/-- The list when the root fixes only some rows of the second tree:
agreement is counted on defined rows. -/
noncomputable def maskedList2 (D2 N A2 : Nat) (code2 : List K) (defined : K → Bool)
    (recv2 : K → Fin 16 → K) (messages : List (Fin N → K)) (rs2 : List K) :
    List (Fin N → K) :=
  messages.filter (fun u => decide (A2 ≤ sumN rs2
    (fun r => bit (defined r && near2 D2 N code2 recv2 u r))))

/-- The masked list keeps the bound, with no completion of the word: the
certificate needs agreement `A2` on the rows counted and at most
`D2 - 1` rows shared by two members, and masking takes rows away from
both. `recv2` is read on defined rows only. -/
theorem maskedList2Cap {n2 D2 A2 L2 c k : Nat} (cert : Level2 n2 D2 A2 L2 c k)
    (N : Nat) (size : N = D2*16)
    (code2 : List K) (nz : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (messages : List (Fin N → K)) (uniq : messages.Nodup)
    (rs2 : List K) (nr : rs2.length = n2) (dr : rs2.Nodup)
    (defined : K → Bool) (recv2 : K → Fin 16 → K) :
    (maskedList2 D2 N A2 code2 defined recv2 messages rs2).length ≤ L2 := by
  apply laneListP n2 A2 (D2-1) L2 c k cert.conv cert.side _ rs2 nr dr
    (fun u r => defined r && near2 D2 N code2 recv2 u r) (uniq.filter _)
  · intro u hu
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  · intro u _ v _ ne
    obtain ⟨p,degree,nzp,zero⟩ := laneWitnessD D2 N 16 size (by decide) code2 nz fits
      cert.small dom nd sz recv2 u v ne
    refine ⟨p,degree,nzp,fun r _ hu hv => ?_⟩
    rw [Bool.and_eq_true] at hu hv
    exact zero r ((eqSame _ _).mp hu.2) ((eqSame _ _).mp hv.2)

omit [IsCharP K 2] in
/-- A member of the masked list is a member of the list of any word that
extends the partial one, since its masked agreement is at most its
agreement with that word. -/
theorem maskedSubTotal (D2 N A2 : Nat) (code2 : List K) (defined : K → Bool)
    (recv2 : K → Fin 16 → K) (messages : List (Fin N → K)) (rs2 : List K)
    (u : Fin N → K) (hu : u ∈ maskedList2 D2 N A2 code2 defined recv2 messages rs2) :
    u ∈ list2 D2 N A2 code2 recv2 messages rs2 := by
  obtain ⟨mem,near⟩ := List.mem_filter.mp hu
  refine List.mem_filter.mpr ⟨mem,_root_.decide_eq_true (Nat.le_trans (of_decide_eq_true near) ?_)⟩
  apply leN
  intro r _
  cases defined r <;> cases near2 D2 N code2 recv2 u r <;> decide
#print axioms fixture2
#print axioms key2
#print axioms list2Cap
#print axioms list2Small
#print axioms maskedList2Cap
#print axioms maskedSubTotal
end Level2

section Switch
open Lean.Grind Fold15Switch
variable {K : Type} [Field K] [IsCharP K 2]

/-- `Fold15Switch.switchAfterLastFold` with the second level's list in
the place of `cs` and no hypothesis on its size. The second-tree word
`recv2` is total; `rs2` are its `n2` row points and `code2` its code's
normalizers. From `Doomed3` of the first level's last fold, the tapes on
which both work checks pass and some message within the second level's
agreement of the new word passes the batched claim are at most
`2^-206 + 2^-129 + 1/q` of all tapes. -/
theorem switchWithList [DecidableEq K] {U : Type} {n2 D2 A2 L2 c k : Nat}
    (cert : Level2 n2 D2 A2 L2 c k) (le : L2 ≤ 2^9)
    (N : Nat) (code : List K) (size : N = D2*16)
    (code2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : D2 ≤ 2^code2.length)
    (messages : List (Fin N → K)) (uniq : messages.Nodup)
    (rs2 : List K) (nr2 : rs2.length = n2) (dr2 : rs2.Nodup)
    (recv2 : K → Fin 16 → K)
    (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^46) (gate2 : (work.filter pass2).length ≤ 2^55)
    (lanes : Nat) (deep : List K) (geometry : geometry5 N 1 lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 13)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (rs : List K) (dr : rs.Nodup) (nr : rs.length = n)
    (recv delta : K → Fin 1 → K) (w d : Fin N → K) (target : K)
    (s6 : List K) (responses diff : Fin 6 → K) (constant square x : K) (gs6 : List K)
    (doomed : Fold15Rounds.Doomed3 N 1 lanes code deep rs recv delta w d target 3
      s6 responses diff constant square x gs6)
    (cl : List K → Fin 2 → K) :
    let cs := list2 D2 N A2 code2 recv2 messages rs2
    let last := combine (Fold15Rounds.eqsAt N lanes deep w d target s6 responses diff
      constant square x) gs6
    let tapes := pairs (tuples dom 2)
      (pairs (pairs work (arr rs 35)) (pairs work (tuples dom (1+2+35))))
    let event := fun t : List K × (U × List K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        passB N code cs last.1 last.2 2 (fun r => lin (recv r) (delta r) x 0)
          (fun _ => true) t.1 (cl t.1) t.2.1.2 t.2.2.2
    2^206 * 2^129 * q * (tapes.filter event).length ≤
      (2^129 * q + 2^206 * q + 2^206 * 2^129) * tapes.length := by
  intro cs
  exact switchAfterLastFold N code work pass1 pass2 word gate1 gate2 lanes deep geometry
    nc depth dom nd sz cs
    (list2Small cert le N size code2 nz2 fits dom nd sz messages uniq rs2 nr2 dr2 recv2)
    rs dr nr recv delta w d target s6 responses diff constant square x gs6 doomed cl

/-- The two sizes: the lists are 455 and 454, both within 2^9, and the
lane degrees 399 and 394 fit a code of 9 normalizers. A second-level
message is the first level's one-lane message: 399 * 16 and 394 * 16 are
the first level's lane degrees 6,384 and 6,304 (`size` in `list2Cap`). -/
theorem sizes :
    455 ≤ 2^9 ∧ 454 ≤ 2^9 ∧ 399 ≤ 2^9 ∧ 394 ≤ 2^9 ∧ 131072 = 2^17 ∧
    399*16 - 394*16 = 80 := by decide
#print axioms sizes
#print axioms switchWithList
end Switch

end Fold15List2
