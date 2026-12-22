/- Compact mixer sampling in the independent byte-stream experiment.
   Check after W375ScaleCount. Each choice is one little-endian UInt64
   followed by 128-bit field words up to and including the first nonzero
   word. No distributional statement about the concrete XOF is made. -/
import W375ScaleCount
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

abbrev Raw := Data → UInt64

def extendRaw (r : Raw) (l : Lane) (i : Nat) :=
  if h : i < 248 then r (⟨i,h⟩,l) else 0

-- Uniform words, not uniform placements. Never deduplicate the result
-- of visit. Distinct word vectors can select exactly the same anchors.
structure Sampling (F : Type) [Field F] where
  raw : List Raw
  nodup : raw.Nodup
  all : ∀ r, r ∈ raw
  scales : Accepted F

def placed (p : Public Data F) (r : Raw) (v : Scales F) :=
  { p with mixer := visit (extendRaw r) v }

omit [IsCharP F 2] [DecidableEq F] in
theorem legal (p : Public Data F) (r : Raw) (s : Accepted F)
    (v : Scales F) (hv : v ∈ s.values) : Legal (placed p r v).mixer :=
  visitLegal _ _ ((s.support v).1 hv)

theorem nextChoice (r : Raw) (i : Fin 248) (l : Lane) :
    (chosen (extendRaw r l) ⟨i.val,by omega⟩).val =
      i.val + (r (i,l)).toNat % (2040-i.val) := by
  simp only [chosen,extendRaw,dite_eq_left i.isLt]

-- Words mapping to residue j are j, j+n, ... below 2^64.
def multiplicity (n j : Nat) :=
  2^64 / n + (if j < 2^64 % n then 1 else 0)

theorem fiber (n j k : Nat) (pos : 0 < n) (lt : j < n) :
    k < multiplicity n j ↔ j+n*k < 2^64 := by
  have rem := Nat.mod_lt (2^64) pos
  have splitEq := Nat.mod_add_div (2^64) n
  have up (h : k < 2^64/n) : n*k+n ≤ n*(2^64/n) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  have down (h : k > 2^64/n) : n*(2^64/n)+n ≤ n*k := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  unfold multiplicity
  rcases Nat.lt_trichotomy k (2^64/n) with h|h|h
  · have := up h; split <;> omega
  · rw [h]; split <;> omega
  · have := down h; split <;> omega

def preimages (n j : Nat) :=
  (List.range (multiplicity n j)).map (fun k => (j+n*k).toUInt64)

theorem preimageLaw (n j : Nat) (pos : 0 < n) (lt : j < n) :
    (preimages n j).Nodup ∧ (preimages n j).length = multiplicity n j ∧
    ∀ x : UInt64, x ∈ preimages n j ↔ x.toNat % n = j := by
  have exactWord (k : Nat) (hk : k ∈ List.range (multiplicity n j)) :
      (j+n*k).toUInt64.toNat = j+n*k := by
    have h := (fiber n j k pos lt).1 (List.mem_range.mp hk)
    exact Nat.mod_eq_of_lt h
  refine ⟨?_,by simp only [preimages,List.length_map,List.length_range],?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_range)
    intro k m hk hm ne e
    have a := congrArg UInt64.toNat e
    rw [exactWord k hk,exactWord m hm] at a
    exact ne (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel a))
  · intro x
    constructor
    · intro hx
      obtain ⟨k,h,rfl⟩ := List.mem_map.mp hx
      rw [exactWord k h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    · intro hx
      have e : j+n*(x.toNat/n) = x.toNat := by rw [← hx,Nat.mod_add_div]
      have h : x.toNat/n ∈ List.range (multiplicity n j) := by
        apply List.mem_range.mpr
        rw [fiber _ _ _ pos lt,e]; exact x.toNat_lt
      exact List.mem_map.mpr ⟨_,h,UInt64.toNat_inj.mp ((exactWord _ h).trans e)⟩

-- Cell boundaries are determined by the first nonzero word. For any
-- fixed retry counts, each pair of raw and accepted vectors has one
-- encoding and all encodings consume the same number of bytes.
structure Chunk (F : Type) where
  choice : UInt64
  attempts : List F

def code (retry : Data → Nat) (r : Raw) (v : Scales F) (i : Data) : Chunk F :=
  ⟨r i,List.replicate (retry i) 0 ++ [v i]⟩

def decode (c : Chunk F) := (c.choice,c.attempts.find? (· != 0))

omit [IsCharP F 2] in
theorem decodeCode (retry : Data → Nat) (r : Raw) (v : Scales F) (ok : Valid v)
    (i : Data) : decode (code retry r v i) = (r i,some (v i)) := by
  have h (n : Nat) :
      (List.replicate n 0 ++ [v i]).find? (· != 0) = some (v i) := by
    induction n with
    | zero => simp [ok i]
    | succ n ih => simp [List.replicate_succ,ih]
  exact congrArg (fun x => (r i,x)) (h _)

omit [IsCharP F 2] [DecidableEq F] in
theorem bytes (retry : Data → Nat) (r : Raw) (v : Scales F) (i : Data) :
    8 + 16*(code retry r v i).attempts.length = 8 + 16*(retry i + 1) := by
  simp [code]

omit [IsCharP F 2] in
theorem uniqueCode (retry : Data → Nat) (r t : Raw) (u v : Scales F)
    (hu : Valid u) (hv : Valid v) (eq : code retry r u = code retry t v) :
    r = t ∧ u = v := by
  have e (i : Data) := congrArg decode (congrFun eq i)
  simp only [decodeCode _ _ _ hu,decodeCode _ _ _ hv,Prod.mk.injEq,Option.some.injEq] at e
  exact ⟨funext fun i => (e i).1,funext fun i => (e i).2⟩

-- For a stream of n independent words, exactly one prefix of length n
-- has no accepted value. In particular the sampler has no retry cap.
omit [Field F] [IsCharP F 2] in
theorem retryTail [Zero F] (a : Alphabet F) (n : Nat) :
    (tapes a.elems n).filter (fun xs => xs.all (· == 0)) = [List.replicate n 0] := by
  induction n with
  | zero => simp [tapes]
  | succ n ih =>
    have h : ∀ l : List F, l.Nodup →
        ((l.flatMap (fun x => (tapes a.elems n).map (x :: ·))).filter
          (fun xs => xs.all (· == 0))) =
        if 0 ∈ l then [List.replicate (n+1) 0] else [] := by
      intro l nd
      induction l with
      | nil => simp
      | cons b l prev =>
        obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
        rw [List.flatMap_cons,List.filter_append,prev nd,List.filter_map]
        by_cases hb : b = 0
        · subst b
          simp [Function.comp_def,ih,fresh,List.replicate_succ]
        · simp [Function.comp_def,hb,Ne.symm hb]
    rw [tapes,h a.elems a.nd,ite_eq_left (a.all _)]

#print axioms preimageLaw
#print axioms retryTail
end Layer.RandomMixer
