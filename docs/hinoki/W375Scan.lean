/- After W375DrawBudget. A deterministic scan may skip coordinates
   or stop early. Decisions depend only on earlier raw words.
   The bound applies to each such scan, without conditioning on the
   chosen prefix or on earlier successes. -/
import W375DrawBudget
namespace Layer.RandomMixer
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

-- Visit the next block in each lane before returning to that lane.
-- The raw array has independent entries, so this is a read order
-- for the proof and does not change the order of swaps in a lane.
def ordinal (i : Data) := i.1.val * 256 + i.2.val

def agrees (r t : Raw) (i : Data) := ∀ j, ordinal j < ordinal i → r j = t j

structure Scan where
  next : Nat → Raw → Option Data
  used : Nat → Raw → List Pad
  cap : ∀ n r, (used n r).length ≤ 1264
  earlier : ∀ n m r i, n < m → next m r = some i →
    ∃ j, next n r = some j ∧ ordinal j < ordinal i
  causal : ∀ n r t i, next n r = some i → agrees r t i →
    next n t = some i ∧ used n t = used n r

def missed (a : Scan) (n : Nat) (r : Raw) :=
  ∃ i, a.next n r = some i ∧ anchor r i ∈ a.used n r

def stalled (a : Scan) (start len : Nat) (r : Raw) :=
  ∀ k < len, missed a (start+k) r

theorem anchorEarlier (r : Raw) (i j : Data) (x : UInt64) (lt : ordinal j < ordinal i) :
    anchor (putWord r i x) j = anchor r j := by
  by_cases e : j.2 = i.2
  · have h : j.1.val+1 ≤ i.1.val := by unfold ordinal at lt; rw [e] at lt; omega
    simp only [anchor,visit,e,priorShuffle r i x _ h]
  · have same : extendRaw (putWord r i x) j.2 = extendRaw r j.2 := by
      funext n
      unfold extendRaw
      split
      next h =>
        have ne : (⟨n,h⟩,j.2) ≠ i := by
          intro eq; have z := congrArg Prod.snd eq; exact e z
        simp [putWord,ne]
      next => rfl
    simp only [anchor,visit,same]

theorem narrow {n : Nat} {p q : Raw → Prop} (h : Streak n p) (sub : ∀ r, q r → p r) :
    Streak n q := by
  cases h with
  | start => exact .start _
  | step prev a inc => exact .step prev a (fun r hr => inc r (sub r hr))

theorem scanStreak (a : Scan) (start len : Nat) : Streak len (stalled a start len) := by
  induction len with
  | zero => exact .start _
  | succ n ih =>
    let slot := fun r => (a.next (start+n) r).getD (0,0)
    let pre := fun r => stalled a start n r ∧ a.next (start+n) r = some (slot r)
    have h : Streak n pre := narrow ih (fun _ h => h.1)
    have stable (r : Raw) (hr : pre r) (x : UInt64) :
        let t := putWord r (slot r) x
        pre t ∧ slot t = slot r ∧ a.used (start+n) t = a.used (start+n) r := by
      let t := putWord r (slot r) x
      have eq (i : Data) (le : ordinal i ≤ ordinal (slot r)) : agrees r t i := by
        intro j lt
        have ne : j ≠ slot r := by intro e; rw [e] at lt; omega
        simp [t,putWord,ne]
      obtain ⟨same,used⟩ := a.causal _ r t _ hr.2 (eq _ (Nat.le_refl _))
      have e : slot t = slot r := by unfold slot; rw [same]; rfl
      refine ⟨⟨?_,same.trans (congrArg some e.symm)⟩,e,used⟩
      intro k hk
      obtain ⟨j,hj,lt⟩ := a.earlier (start+k) _ r _ (by omega) hr.2
      obtain ⟨l,hl,mem⟩ := hr.1 k hk
      obtain rfl := Option.some.inj (hl.symm.trans hj)
      obtain ⟨atSlot,atUsed⟩ := a.causal _ r t _ hl (eq _ (Nat.le_of_lt lt))
      exact ⟨l,atSlot,by rw [atUsed,anchorEarlier r _ _ x lt]; exact mem⟩
    apply Streak.step h ⟨slot,a.used (start+n),a.cap _,stable⟩
    intro r hr
    obtain ⟨i,hi,mem⟩ := hr n (by omega)
    have e : slot r = i := by unfold slot; rw [hi]; rfl
    refine ⟨⟨fun k hk => hr k (by omega),hi.trans (congrArg some e.symm)⟩,?_⟩
    change anchor r (slot r) ∈ a.used (start+n) r
    rw [e]; exact mem

def advances (a : Scan) (r : Raw) := ∀ n < 63488, ¬stalled a n 288 r

omit [IsCharP F 2] [DecidableEq F] in
theorem scanCost (s : Sampling F) (a : Scan) :
    2^128 * count s.raw (fun r => ¬advances a r) ≤ s.raw.length := by
  classical
  apply manyCollisions s _ (fun n => stalled a n 288) _ (fun n _ => scanStreak a n _)
  intro r no
  exact Classical.byContradiction fun none => no (fun n hn h => none ⟨n,hn,h⟩)

-- A deterministic obligation remains. Outside the listed field equalities,
-- produce free moving answers and a scan which cannot finish with a
-- deficient span unless it encountered a long sequence of used pads.
theorem fromScan (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) (g : Fin 63 → Guess F)
    (rows : ∀ d, (∀ j, ¬matchesGuess (g j) d) →
      let t := wide bits d (fun _ => 0)
      Moves t ∧ ∃ a : Scan, ∀ r, advances a r → Grouped t r) :
    2^122 * impossible p bits s e ≤ samples s e := by
  classical
  apply fromSelection p bits s e g
  intro d good
  obtain ⟨m,a,span⟩ := rows d good
  refine ⟨m,fun n => stalled a n 288,fun n _ => scanStreak a n _,?_⟩
  intro r fail
  exact Classical.byContradiction fun none =>
    fail (span r (fun n hn h => none ⟨n,hn,h⟩))

#print axioms scanCost
#print axioms fromScan
end Layer.RandomMixer
