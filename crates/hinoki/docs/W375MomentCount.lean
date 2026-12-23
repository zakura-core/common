/- Count by prefix support, prefix values and reserved column, for any fixed placement. -/
import W375PadCode
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1300

def encoded (n : Fin 2049) (t : Nat) (p : Public Data F) (qs : List (Q F)) (is : List Pad)
    (vs : List F) (i : Pad) (v : Scales F) :=
  ∃ f, InRows qs f ∧ Surplus n t f ∧ usedPrefix n f = is ∧
    recordPads is f = vs ∧ Vanishes p v f i

theorem encodedCost (p : Public Data F) (bits : Nat → F) (reg : RegularBasis bits)
    (xs : List F) (cap : xs.length ≤ 39)
    (n : Fin 2049) (t : Nat) (fit : 16*xs.length ≤ n.val) (qs : List (Q F))
    (rows : ∀ q ∈ qs, LaneMoments bits xs (fun z => dot z q.row))
    (s : Accepted F) (e : Experiment F) (is : List Pad) (vs : List F) (i : Pad) :
    (2^128-1)^(is.length+t) * count s.values (encoded n t p qs is vs i) ≤ s.values.length := by
  by_cases ex : ∃ v, encoded n t p qs is vs i v
  · obtain ⟨v,f,hf,nz,same,recF,miss⟩ := ex
    obtain ⟨js,nd,len,all⟩ := prefixLoaded p v n t f hf.1 nz i miss
    have b := scalePower p f hf.1 e.field s js nd (fun j hj => (all j hj).1)
    rw [e.size] at b
    rw [same] at len
    apply Nat.le_trans _ b
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) len)
    apply monotoneCount
    rintro w ⟨g,hg,_,sameG,recG,van⟩
    have eq := codeUnique bits reg xs cap n fit qs rows f g hf hg (same.trans sameG.symm)
      (by rw [same,recF,recG])
    subst g
    exact fun j hj => van j (all j hj).2
  · unfold count
    rw [List.filter_eq_nil_iff.mpr (by
      intro v _; simp only [decide_eq_true_eq]; exact fun h => ex ⟨v,h⟩)]
    simp

def prefixEvent (n : Fin 2049) (t : Nat) (p : Public Data F) (qs : List (Q F)) (is : List Pad) (v : Scales F) :=
  ∃ f, InRows qs f ∧ Surplus n t f ∧ usedPrefix n f = is ∧ ∃ i, Vanishes p v f i

theorem prefixCost (p : Public Data F) (bits : Nat → F) (reg : RegularBasis bits)
    (xs : List F) (cap : xs.length ≤ 39)
    (n : Fin 2049) (t : Nat) (fit : 16*xs.length ≤ n.val) (qs : List (Q F))
    (rows : ∀ q ∈ qs, LaneMoments bits xs (fun z => dot z q.row))
    (k : Nat) (room : n.val + k + 12 ≤ 128*t) (limit : n.val + t ≤ 1251)
    (s : Accepted F) (e : Experiment F) (is : List Pad) (small : is.length ≤ n.val) :
    2^(n.val+k) * count s.values (prefixEvent n t p qs is) ≤ s.values.length := by
  let pool := tapes e.field.elems is.length
  have bound := unionScaled pool s.values
    (fun vs v => ∃ i ∈ List.finRange 2048, encoded n t p qs is vs i v)
    ((2^128-1)^(is.length+t)) (2048*s.values.length) (by
      intro vs _
      have a := unionScaled (List.finRange 2048) s.values (encoded n t p qs is vs)
        ((2^128-1)^(is.length+t)) s.values.length
        (fun i _ => encodedCost p bits reg xs cap n t fit qs rows s e is vs i)
      rw [List.length_finRange] at a; exact a)
  unfold pool at bound
  rw [tapeCount,e.size] at bound
  apply scaleRatio is.length (is.length+t) _ _ _ (by omega) (by omega)
  apply Nat.le_trans _ bound
  apply Nat.mul_le_mul_left
  apply monotoneCount
  rintro v ⟨f,hf,data,same,i,miss⟩
  have mem := allLists e.field.elems (recordPads is f) (fun _ _ => e.field.all _)
  rw [show (recordPads is f).length = is.length by simp [recordPads]] at mem
  exact ⟨_,mem,i,List.mem_finRange _,f,hf,data,same,rfl,miss⟩

theorem surplusCost (p : Public Data F) (bits : Nat → F) (reg : RegularBasis bits)
    (xs : List F) (cap : xs.length ≤ 39)
    (n : Fin 2049) (t : Nat) (fit : 16*xs.length ≤ n.val) (qs : List (Q F))
    (rows : ∀ q ∈ qs, LaneMoments bits xs (fun z => dot z q.row))
    (k : Nat) (room : n.val + k + 12 ≤ 128*t) (limit : n.val + t ≤ 1251)
    (s : Accepted F) (e : Experiment F) :
    2^k * count s.values (fun v => ∃ f, InRows qs f ∧ Surplus n t f ∧ ∃ i, Vanishes p v f i) ≤ s.values.length := by
  have bound := unionScaled (subsets (prefixPads n)) s.values (prefixEvent n t p qs)
    (2^(n.val+k)) s.values.length (by
      intro is _
      by_cases small : is.length ≤ n.val
      · exact prefixCost p bits reg xs cap n t fit qs rows k room limit s e is small
      · unfold count
        rw [List.filter_eq_nil_iff.mpr (by
          intro v _; simp only [decide_eq_true_eq]
          rintro ⟨f,_,_,rfl,_⟩
          exact small (Nat.le_trans (List.length_filter_le _ _) (by simp [prefixPads])))]
        simp)
  rw [subsetCount,show (prefixPads n).length = n.val by simp [prefixPads],
    Nat.pow_add,Nat.mul_assoc] at bound
  apply Nat.le_trans _ (Nat.le_of_mul_le_mul_left bound (Nat.two_pow_pos _))
  apply Nat.mul_le_mul_left
  apply monotoneCount
  rintro v ⟨f,hf,data,miss⟩
  exact ⟨usedPrefix n f,filterMem _ _,f,hf,data,rfl,miss⟩

theorem momentCost (p : Public Data F) (bits : Nat → F) (reg : RegularBasis bits)
    (xs : List F) (cap : xs.length ≤ 16) (qs : List (Q F))
    (rows : ∀ q ∈ qs, LaneMoments bits xs (fun z => dot z q.row))
    (s : Accepted F) (e : Experiment F) :
    2^500 * count s.values (fun v => Residual p v qs) ≤ s.values.length := by
  apply Nat.le_trans _ (surplusCost p bits reg xs (by omega) 256 6
    (by change 16*xs.length ≤ 256; omega) qs rows 500 (by decide) (by decide) s e)
  apply Nat.mul_le_mul_left
  apply monotoneCount
  rintro v ⟨f,hf,data,miss⟩
  exact ⟨f,hf,extraPads bits reg xs cap f (inLaneSpan bits xs qs rows f hf) data,miss⟩

#print axioms momentCost

end Layer.Direct.Witness
