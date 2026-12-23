/- After W375PatternShuffle. For up to 448 candidate anchors, each
   successive collision costs a factor of four, including rounding. -/
import W375PatternShuffle
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

omit [IsCharP F 2] [DecidableEq F] in
theorem smallLands (s : Sampling F) (is : List Pad) (c : Nat) (small : c * is.length ≤ 1792) (cap : is.length ≤ 448)
    (js : List Data) (ord : Ordered js) :
    c^js.length * count s.raw (lands is js) ≤ s.raw.length := by
  rw [← List.reverse_reverse js] at ord ⊢
  generalize js.reverse = l at ord ⊢
  induction l with
  | nil =>
    rw [List.reverse_nil,List.length_nil,Nat.pow_zero,Nat.one_mul]
    exact List.length_filter_le _ _
  | cons j l ih =>
    rw [List.reverse_cons] at ord ⊢
    obtain ⟨pr,_,before⟩ := List.pairwise_append.mp ord
    have stable (r : Raw) (hr : lands is l.reverse r) (x : UInt64) :
        lands is l.reverse (putWord r j x) := by
      intro k hk
      rw [anchorEarlier r j k x (before k hk j (by simp))]
      exact hr k hk
    let a : Trial (lands is l.reverse) :=
      ⟨fun _ => j,fun _ => is,fun _ => by omega,fun r hr x => ⟨stable r hr x,rfl,rfl⟩⟩
    have b := wordBound s a is.length (fun _ => Nat.le_refl _)
    have bound : c * (is.length * RandomMixer.limit) ≤ 2^64 := by
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ small) (by unfold RandomMixer.limit; decide)
    have est : c * count s.raw (collision a) ≤ count s.raw (lands is l.reverse) := by
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (2:Nat)^64)
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left c b)
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ bound
    have sub := monotoneCount s.raw (lands is (l.reverse ++ [j])) (collision a)
      (fun r h => ⟨fun k hk => h k (List.mem_append_left _ hk),h j (by simp)⟩)
    rw [List.length_append,List.length_singleton,Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans _ (ih pr)
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ sub) est)

theorem allLists {A : Type} (xs : List A) (ys : List A) (sub : ys ⊆ xs) :
    ys ∈ tapes xs ys.length := by
  induction ys with
  | nil => simp [tapes]
  | cons y ys ih =>
    rw [List.length_cons,tapes]
    exact List.mem_flatMap.mpr ⟨y,sub (by simp),List.mem_map.mpr
      ⟨ys,ih (fun _ h => sub (by simp [h])),rfl⟩⟩

omit [IsCharP F 2] [DecidableEq F] in
theorem packPads (p : Public Data F) (f : Z F → F) (t : Nat)
    (few : ¬WideSupport p f t) :
    ∃ is ∈ tapes (List.finRange 2048) t, ∀ i, Loaded p f i → i ∈ is := by
  classical
  let js := (List.finRange 2048).filter fun i => decide (Loaded p f i)
  have le : js.length ≤ t := by
    apply Nat.le_of_not_lt; intro h
    exact few ⟨js,List.Nodup.sublist List.filter_sublist (List.nodup_finRange _),
      Nat.le_of_lt h,fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2⟩
  let is := js ++ List.replicate (t-js.length) (0:Pad)
  have size : is.length = t := by simp [is]; omega
  refine ⟨is,?_,fun i hi => List.mem_append_left _
    (List.mem_filter.mpr ⟨List.mem_finRange _,_root_.decide_eq_true hi⟩)⟩
  have a := allLists (List.finRange 2048) is (fun _ _ => List.mem_finRange _)
  rw [size] at a; exact a

def ShortCompression (p : Public Data F) (qs : List (Q F)) (n t : Nat) (r : Raw) :=
  ∃ f, InRows qs f ∧ n ≤ (live f dataSlots).length ∧ ¬WideSupport (base p r) f t

theorem shortCount (p : Public Data F) (qs : List (Q F)) (s : Sampling F)
    (n t c : Nat) (small : t ≤ 448) (fit : c*t ≤ 1792) :
    (15*c)^n * count s.raw (ShortCompression p qs n t) ≤
      2048^t * 16^qs.length * 16^n * s.raw.length := by
  let event := fun is js r => Ordered js ∧ js.length = n ∧ lands is js r
  let ps := patterns dataSlots qs n
  let pool := tapes (List.finRange 2048) t
  have both := unionScaled pool s.raw (fun is r => ∃ js ∈ ps, event is js r)
    (c^n) (ps.length * s.raw.length) (by
      intro is his
      have len := tapeLength _ _ _ his
      apply unionScaled
      intro js _
      by_cases h : Ordered js ∧ js.length = n
      · have b := smallLands s is c (by rw [len]; exact fit) (by omega) js h.1
        rw [h.2] at b
        exact Nat.le_trans (Nat.mul_le_mul_left _
          (monotoneCount _ _ _ (fun _ hr => hr.2.2))) b
      · unfold count
        rw [List.filter_eq_nil_iff.mpr (by
          intro r _; simp only [decide_eq_true_eq]; exact fun hr => h ⟨hr.1,hr.2.1⟩)]
        simp)
  have sub : count s.raw (ShortCompression p qs n t) ≤ count s.raw
      (fun r => ∃ is ∈ pool, ∃ js ∈ ps, event is js r) := by
    apply monotoneCount
    rintro r ⟨f,hf,le,few⟩
    obtain ⟨is,hi,h⟩ := packPads _ _ _ few
    refine ⟨is,hi,_,patternMem dataSlots qs f hf n le,
      List.Pairwise.take (List.Pairwise.filter _ orderedData),?_,?_⟩
    · rw [List.length_take,Nat.min_eq_left le]
    · intro j hj
      have nz : coeffAt f j ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).2
      exact h _ ⟨j,rfl,nz⟩
  have b := Nat.le_trans (Nat.mul_le_mul_left _ sub) both
  rw [show pool.length = 2048^t by unfold pool; rw [tapeCount,List.length_finRange]] at b
  have a : 15^n * ps.length ≤ 16^qs.length * 16^n := patternBound _ _ _
  rw [Nat.mul_pow,Nat.mul_assoc]
  calc
    _ ≤ _ := Nat.mul_le_mul_left (15^n) b
    _ = (15^n * ps.length) * (2048^t * s.raw.length) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ a
    _ = _ := by ac_rfl

#print axioms shortCount

end Layer.Direct.Witness
