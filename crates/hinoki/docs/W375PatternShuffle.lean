/- After W375SupportPatterns and W375DenseResidual. Bound simultaneous
   collisions in a fixed set by revealing words in ordinal order. The
   proof uses the raw UInt64 law, including its remainder bias. -/
import W375SupportPatterns
import W375DenseResidual
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Ordered (js : List Data) := js.Pairwise fun a b => ordinal a < ordinal b

theorem orderedData : Ordered dataSlots := by
  have inc (n : Nat) : (List.finRange n).Pairwise fun a b => a.val < b.val := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt; simpa using lt
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (inc _)
    intro a b h; simp only [ordinal]; omega
  · apply List.Pairwise.imp _ (inc _)
    intro a b h x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    simp only [ordinal]; omega

def lands (is : List Pad) (js : List Data) (r : Raw) :=
  ∀ j ∈ js, RandomMixer.anchor r j ∈ is

theorem landsStreak (is : List Pad) (small : is.length ≤ 1264) (js : List Data)
    (ord : Ordered js) : Streak js.length (lands is js) := by
  rw [← List.reverse_reverse js] at ord ⊢
  generalize js.reverse = l at ord ⊢
  induction l with
  | nil => exact .start _
  | cons j l ih =>
    rw [List.reverse_cons] at ord ⊢
    obtain ⟨pr,_,before⟩ := List.pairwise_append.mp ord
    rw [List.length_append,List.length_singleton]
    have stable (r : Raw) (hr : lands is l.reverse r) (x : UInt64) :
        lands is l.reverse (putWord r j x) := by
      intro k hk
      rw [anchorEarlier r j k x (before k hk j (by simp))]
      exact hr k hk
    let a : Trial (lands is l.reverse) :=
      ⟨fun _ => j,fun _ => is,fun _ => small,fun r hr x => ⟨stable r hr x,rfl,rfl⟩⟩
    exact .step (ih pr) a (fun r h =>
      ⟨fun k hk => h k (List.mem_append_left _ hk),h j (by simp)⟩)

def subsets {A : Type} : List A → List (List A)
  | [] => [[]]
  | i::is => subsets is ++ (subsets is).map (i :: ·)

theorem subsetCount {A : Type} (is : List A) : (subsets is).length = 2^is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]; omega

theorem filterMem {A : Type} (is : List A) (f : A → Bool) : is.filter f ∈ subsets is := by
  induction is with
  | nil => simp [subsets]
  | cons i is ih =>
    rw [subsets,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

def Compressed (p : Public Data F) (qs : List (Q F)) (n : Nat) (r : Raw) :=
  ∃ f, InRows qs f ∧ n ≤ (live f dataSlots).length ∧ ¬WideSupport (base p r) f 1252

theorem compressionLists (p : Public Data F) (qs : List (Q F))
    (n : Nat) (r : Raw) (h : Compressed p qs n r) :
    ∃ is ∈ subsets (List.finRange 2048), ∃ js ∈ patterns dataSlots qs n,
      is.length ≤ 1264 ∧ Ordered js ∧ js.length = n ∧ lands is js r := by
  classical
  obtain ⟨f,hf,le,few⟩ := h
  let is := (List.finRange 2048).filter fun i => decide (Loaded (base p r) f i)
  refine ⟨is,filterMem _ _,_,patternMem dataSlots qs f hf n le,?_,
    List.Pairwise.take (List.Pairwise.filter _ orderedData),?_,?_⟩
  · apply Nat.le_of_not_lt; intro big
    exact few ⟨is,List.Nodup.sublist List.filter_sublist (List.nodup_finRange _),
      (by omega),fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2⟩
  · rw [List.length_take,Nat.min_eq_left le]
  · intro j hj
    have nz : coeffAt f j ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).2
    exact List.mem_filter.mpr ⟨List.mem_finRange _,_root_.decide_eq_true ⟨j,rfl,nz⟩⟩


set_option exponentiation.threshold 2100 in
theorem compressionBound (p : Public Data F) (qs : List (Q F)) (s : Sampling F) (n : Nat) :
    (15*17)^n * count s.raw (Compressed p qs n) ≤
      2^2048 * 16^qs.length * (16*12)^n * s.raw.length := by
  let event := fun (is : List Pad) (js : List Data) (r : Raw) =>
    is.length ≤ 1264 ∧ Ordered js ∧ js.length = n ∧ lands is js r
  let ps := patterns dataSlots qs n
  have one (is : List Pad) (js : List Data) (_ : js ∈ ps) :
      17^n * count s.raw (event is js) ≤ 12^n * s.raw.length := by
    by_cases h : ∃ r, event is js r
    · obtain ⟨r,small,ord,sz,_⟩ := h
      have b := consecutive s (landsStreak is small js ord)
      rw [sz] at b
      exact Nat.le_trans (Nat.mul_le_mul_left _
        (monotoneCount _ _ _ (fun _ hr => hr.2.2.2))) b
    · unfold count
      rw [List.filter_eq_nil_iff.mpr (by
        intro r _; simp only [decide_eq_true_eq]; exact fun hr => h ⟨r,hr⟩)]
      simp
  have both := unionScaled (subsets (List.finRange 2048)) s.raw
    (fun is r => ∃ js ∈ ps, event is js r) (17^n) (ps.length * (12^n*s.raw.length))
    (fun is _ => unionScaled ps s.raw (event is) _ _ (one is))
  rw [subsetCount,List.length_finRange] at both
  have b := Nat.le_trans (Nat.mul_le_mul_left _ (monotoneCount s.raw (Compressed p qs n) _
    (compressionLists p qs n))) both
  have t : 15^n * ps.length ≤ 16^qs.length * 16^n := patternBound _ _ _
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
  calc
    _ ≤ _ := Nat.mul_le_mul_left (15^n) b
    _ = (15^n * ps.length) * (2^2048 * 12^n * s.raw.length) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ t
    _ = _ := by ac_rfl

private theorem ratio (k : Nat) :
    2^(9*k) * (16*12)^(22*k) ≤ (15*17)^(22*k) := by
  rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) k

private theorem cancelRatio (k m x y padExp : Nat) (exp : 9*k = padExp+4*m+246)
    (h : (15*17)^(22*k) * x ≤ 2^padExp * 16^m * (16*12)^(22*k) * y) : 2^246 * x ≤ y := by
  have e : (2:Nat)^(9*k) = (2^padExp * 16^m) * 2^246 := by
    rw [show (16:Nat) = 2^4 by rfl,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,exp]
  have b := Nat.le_trans (Nat.mul_le_mul_right _ (ratio k)) h
  rw [e,Nat.mul_right_comm _ (2^246),Nat.mul_assoc _ (2^246)] at b
  have pos : 0 < 2^padExp * 16^m * (16*12)^(22*k) := Nat.mul_pos
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  exact Nat.le_of_mul_le_mul_left b pos

theorem compressedFixed (p : Public Data F) (s : Sampling F) (bits : Nat → F) (d : Draws F) :
    2^246 * count s.raw (Compressed p (fixed (wide bits d (fun _ => 0))) 17820) ≤
      s.raw.length := by
  let qs := fixed (wide bits d (fun _ => 0))
  have h := compressionBound p qs s (22*810)
  rw [show qs.length = 1249 from (sizes _ 0).1] at h
  exact cancelRatio 810 1249 (count s.raw (Compressed p qs (22*810))) s.raw.length 2048 rfl h

#print axioms compressedFixed

end Layer.Direct.Witness
