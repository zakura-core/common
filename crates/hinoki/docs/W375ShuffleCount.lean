/- After W375Columns. Resample one UInt64 without assuming that
   the pads in a lane are independent or exactly uniform. -/
import W375Columns
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Concrete
variable {F : Type} [Field F]

def putWord (r : Raw) (i : Data) (x : UInt64) : Raw := fun j => if j = i then x else r j

theorem priorShuffle (r : Raw) (i : Data) (x : UInt64) (n : Nat) (le : n ≤ i.1.val) :
    shuffled (extendRaw (putWord r i x) i.2) n = shuffled (extendRaw r i.2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < 248 := by omega
    have ne : (⟨n,lt⟩,i.2) ≠ i := by
      intro h; have := congrArg (fun j : Data => j.1.val) h; simp only at this; omega
    have h : extendRaw (putWord r i x) i.2 n = extendRaw r i.2 n := by
      simp [extendRaw,lt,putWord,ne]
    funext k
    rw [shuffled,shuffled,ih (by omega)]
    simp only [chosen,h]

theorem emit (r : Raw) (i : Data) :
    anchor r i = eligible i.2 (shuffled (extendRaw r i.2) i.1.val
      (chosen (extendRaw r i.2) ⟨i.1.val,by omega⟩)) := by
  simp only [anchor,visit,shuffled,dite_eq_left (show i.1.val < 2040 by omega),swap,ite_true]

def limit := 2^64 / 1793 + 1
def quotient (r : Raw) (i : Data) : Fin limit :=
  ⟨(r i).toNat / (2040-i.1.val),by
    have h := Nat.div_le_div_left (a := (r i).toNat) (show 1793 ≤ 2040-i.1.val by omega) (by decide)
    have g := (r i).toNat_lt
    unfold limit; omega⟩

-- The output pad and the quotient recover the overwritten word.
theorem recover (r t : Raw) (i : Data) (x : UInt64)
    (same : putWord r i x = putWord t i x)
    (pad : anchor r i = anchor t i) (q : quotient r i = quotient t i) : r = t := by
  have h := priorShuffle r i x i.1.val (Nat.le_refl _)
  rw [same,priorShuffle t i x _ (Nat.le_refl _)] at h
  rw [emit,emit,h] at pad
  have ch := congrArg Fin.val (shuffledInj _ _ _ _ (eligibleInj _ _ _ pad))
  rw [nextChoice,nextChoice] at ch
  have rem := Nat.add_left_cancel ch
  have div := congrArg Fin.val q
  simp only [quotient] at div
  funext j
  by_cases e : j = i
  · subst j
    apply UInt64.toNat_inj.mp
    have k := Nat.mod_add_div (r i).toNat (2040-i.1.val)
    rw [rem,div,Nat.mod_add_div] at k
    exact k.symm
  · simpa [putWord,e] using congrFun same j

-- The slot, the forbidden pads and the event already reached must
-- be determined without reading the word about to be revealed.
structure Trial (before : Raw → Prop) where
  slot : Raw → Data
  used : Raw → List Pad
  cap : ∀ r, (used r).length ≤ 1264
  stable : ∀ r, before r → ∀ x, let t := putWord r (slot r) x
    before t ∧ slot t = slot r ∧ used t = used r

def collision {before : Raw → Prop} (a : Trial before) (r : Raw) :=
  before r ∧ anchor r (a.slot r) ∈ a.used r

omit [Field F] in
theorem stablePut {before : Raw → Prop} (a : Trial before) (r t : Raw)
    (hr : before r) (ht : before t) (x y : UInt64)
    (eq : putWord r (a.slot r) x = putWord t (a.slot t) y) :
    a.slot r = a.slot t ∧ x = y := by
  have s := (a.stable r hr x).2.1
  rw [eq,(a.stable t ht y).2.1] at s
  rw [s] at eq
  exact ⟨s.symm,by simpa [putWord] using congrFun eq (a.slot r)⟩

theorem encodingBound (s : Sampling F) {before : Raw → Prop} (a : Trial before)
    (cap : Nat) (small : ∀ r, (a.used r).length ≤ cap)
    (words : List UInt64) (nd : words.Nodup) (codes : List (Fin limit)) (all : ∀ i, i ∈ codes) :
    count s.raw (collision a) * words.length ≤ count s.raw before * (cap*codes.length) := by
  classical
  let bad := s.raw.filter fun r => decide (collision a r)
  let pre := s.raw.filter fun r => decide (before r)
  let src := Salted.pairs bad (fun _ => words)
  let payload := fun r => Salted.pairs (a.used r) (fun _ => codes)
  let dst := Salted.pairs pre payload
  let pack := fun z : Raw × UInt64 =>
    (putWord z.1 (a.slot z.1) z.2,anchor z.1 (a.slot z.1),quotient z.1 (a.slot z.1))
  have hit (r : Raw) (x : UInt64) (h : (r,x) ∈ src) : collision a r :=
    of_decide_eq_true (List.mem_filter.mp (Salted.memPairs.mp h).1).2
  have inj : (src.map pack).Nodup := by
    apply List.pairwise_map.mpr
    have n := Salted.distinctPairs bad words (List.Nodup.sublist List.filter_sublist s.nodup) nd
    apply List.Pairwise.imp_of_mem _ n
    rintro ⟨r,x⟩ ⟨t,y⟩ hr ht ne eq
    simp only [pack,Prod.mk.injEq] at eq
    obtain ⟨slot,xy⟩ := stablePut a r t (hit r x hr).1 (hit t y ht).1 x y eq.1
    rw [slot,xy] at eq
    exact ne (Prod.ext (recover r t _ _ eq.1 eq.2.1 eq.2.2) xy)
  have sub : src.map pack ⊆ dst := by
    intro z hz
    obtain ⟨⟨r,x⟩,h,rfl⟩ := List.mem_map.mp hz
    obtain ⟨b,pad⟩ := hit r x h
    obtain ⟨b',_,same⟩ := a.stable r b x
    apply Salted.memPairs.mpr
    refine ⟨List.mem_filter.mpr ⟨s.all _,decide_eq_true b'⟩,Salted.memPairs.mpr ⟨?_,all _⟩⟩
    rw [same]; exact pad
  have bd := Nat.le_trans (inj.length_le_of_subset sub)
    (Salted.limitPairs pre payload (cap*codes.length) (by
      intro r
      unfold payload
      rw [Salted.countPairs]
      exact Nat.mul_le_mul_right _ (small r)))
  rw [List.length_map,Salted.countPairs] at bd
  exact bd

theorem wordBound (s : Sampling F) {before : Raw → Prop} (a : Trial before)
    (cap : Nat) (small : ∀ r, (a.used r).length ≤ cap) :
    count s.raw (collision a) * 2^64 ≤ count s.raw before * (cap * limit) := by
  let words := (List.range (2^64)).map Nat.toUInt64
  have nd : words.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_range)
    intro i j hi hj ne eq
    have k := congrArg UInt64.toNat eq
    have e (n : Nat) (h : n ∈ List.range (2^64)) : n.toUInt64.toNat = n :=
      Nat.mod_eq_of_lt (List.mem_range.mp h)
    rw [e _ hi,e _ hj] at k
    exact ne k
  have h := encodingBound s a cap small words nd (List.finRange limit) (by simp)
  simp only [words,List.length_map,List.length_range,List.length_finRange] at h
  exact h

theorem oneStep (s : Sampling F) {before : Raw → Prop} (a : Trial before) :
    17 * count s.raw (collision a) ≤ 12 * count s.raw before := by
  have h := wordBound s a 1264 a.cap
  unfold limit at h
  omega

-- Each stage may discard runs. Replacing the next raw word must
-- leave admission to that stage and the selection rule unchanged.
inductive Streak : Nat → (Raw → Prop) → Prop
  | start (p : Raw → Prop) : Streak 0 p
  | step {n : Nat} {p q : Raw → Prop} (prev : Streak n p)
      (a : Trial p) (sub : ∀ r, q r → collision a r) : Streak (n+1) q

theorem monotoneCount {A : Type} (xs : List A) (p q : A → Prop)
    (h : ∀ x, p x → q x) : count xs p ≤ count xs q := by
  classical
  unfold count
  induction xs with
  | nil => simp
  | cons x l ih =>
    by_cases hp : p x
    · simpa [hp,h x hp] using ih
    · by_cases hq : q x <;> simp [hp,hq] <;> omega

theorem consecutive (s : Sampling F) {n : Nat} {p : Raw → Prop} (h : Streak n p) :
    17^n * count s.raw p ≤ 12^n * s.raw.length := by
  induction h with
  | start p =>
    simp only [Nat.pow_zero,Nat.one_mul,count]
    exact List.length_filter_le _ _
  | @step n p q prev a sub ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ 12]
    have h := Nat.le_trans (Nat.mul_le_mul_left 17 (monotoneCount s.raw _ _ sub)) (oneStep s a)
    apply Nat.le_trans (Nat.mul_le_mul_left (17^n) h)
    rw [Nat.mul_left_comm,Nat.mul_comm (12^n),Nat.mul_assoc]
    exact Nat.mul_le_mul_left 12 ih

#print axioms consecutive
end Layer.RandomMixer
