/- The pair-test kernel includes all later observations and pad-only rows. -/
import W375PairQueries
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] msg novel

def laterRows (s : Wide F) (q : Q F) :=
  PadOnly q ∨ (∃ (i : Fin 4) (j : Fin 12), i.val ≠ 0 ∧ q = s.deep₁ i j) ∨
    (∃ i, q = s.switchPins i) ∨ (∃ i j, q = s.deep₂ i j) ∨
    (∃ i j, q = s.last i j) ∨ (∃ i, q = s.message i)

omit [DecidableEq F] in
theorem deepAfter (bits : Nat → F) (d : Draws F) (b : DataBlock) (j : PairIndex)
    (n k : Nat) (lo : 1 ≤ n) (hi : n ≤ 7) :
    dot (testPair d b j) (deepRow bits d n k) = 0 := by
  apply vanishGather
  intro i lt
  apply laterZero d b j n lo (by omega)
  unfold half at lt
  rw [show 16-n = (15-n)+1 by omega,Nat.pow_succ]
  omega

theorem laterAfter (bits : Nat → F) (d : Draws F) (target : Vec F)
    (qs : List (Q F)) (rows : ∀ q ∈ qs, laterRows (wide bits d target) q)
    (u : Z F → F) (hu : InRows qs u) : AfterFirst d u := by
  intro b j
  apply hu.2
  intro q hq
  rcases rows q hq with pad|⟨i,k,ne,rfl⟩|⟨i,rfl⟩|⟨i,k,rfl⟩|⟨i,k,rfl⟩|⟨i,rfl⟩
  · refine Eq.trans ?_ (zeroDot q.row)
    apply pad
    intro i; simp [testPair,axpy,unitVec]; grind
  · exact deepAfter bits d b j i.val k.val (by omega) (by omega)
  · simp only [wide]
    apply vanishGather
    intro k hk
    exact laterZero d b j 4 (by decide) (by decide) k hk
  · exact deepAfter bits d b j (i.val+4) k.val (by omega) (by omega)
  · simp only [wide,leaf]
    apply vanishGather
    intro t ht
    apply laterZero d b j 4 (by decide) (by decide)
    unfold sent; split <;> omega
  · exact laterZero d b j 8 (by decide) (by decide) i.val i.isLt

#print axioms laterAfter

end Layer.Direct.Witness
