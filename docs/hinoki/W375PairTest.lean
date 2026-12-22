/- Adjacent input tests annihilate every observation made after the first fold. -/
import W375NovelMass
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev PairIndex := Fin 128
def leftLane (j : PairIndex) : Lane := ⟨2*j.val,by omega⟩
def rightLane (j : PairIndex) : Lane := ⟨2*j.val+1,by omega⟩
def pairSlot (b : DataBlock) (j : PairIndex) := (b.val+8)*128+j.val

def testPair (d : Draws F) (b : DataBlock) (j : PairIndex) : Z F :=
  axpy (d.fold 0) (unitVec (.inr (b,leftLane j)))
    (axpy (1+d.fold 0) (unitVec (.inr (b,rightLane j))) (fun _ => 0))

omit [IsCharP F 2] [DecidableEq F] in
theorem inputProbe (b : DataBlock) (l : Lane) (k : Nat) (hk : k < 65536) :
    dot (unitVec (.inr (b,l)) : Z F) (input k) =
      if k = (b.val+8)*256+l.val then 1 else 0 := by
  simp only [input,loc,dot,unitVec]
  split <;> simp [Prod.ext_iff,Fin.ext_iff] <;> grind

omit [IsCharP F 2] [DecidableEq F] in
theorem testInput (d : Draws F) (b : DataBlock) (j : PairIndex) (k : Nat) (hk : k < 32768) :
    dot (testPair d b j) (input (2*k)) = (if k = pairSlot b j then d.fold 0 else 0) ∧
    dot (testPair d b j) (input (2*k+1)) = (if k = pairSlot b j then 1+d.fold 0 else 0) := by
  have a := inputProbe (F:=F) b (leftLane j) (2*k) (by omega)
  have t := inputProbe (F:=F) b (rightLane j) (2*k) (by omega)
  have c := inputProbe (F:=F) b (leftLane j) (2*k+1) (by omega)
  have u := inputProbe (F:=F) b (rightLane j) (2*k+1) (by omega)
  simp only [testPair,dotAdd,zeroDot,a,t,c,u]; simp only [leftLane,rightLane,pairSlot]
  constructor <;> grind only

attribute [local irreducible] msg

omit [DecidableEq F] in
theorem propagateZero (d : Draws F) (z : Z F)
    (baseZero : ∀ k < 32768, dot z (foldWords input (d.fold 0) k) = 0)
    (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 8) (k : Nat) (hk : k < 2^(16-n)) :
    dot z (msg d n k) = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have step : msg d (n+1) = foldWords (msg d n) (d.fold ⟨n,by omega⟩) := msgNext d ⟨n,by omega⟩
    rw [step]
    simp only [foldWords,scaleDot,appendDot]
    by_cases e : n = 0
    · subst n
      have init : msg d 0 = input := by unfold msg; simp
      rw [init]
      have a := baseZero k hk
      simp only [foldWords,scaleDot,appendDot] at a
      exact a
    · have size : 2^(16-n) = 2^(16-(n+1))*2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      rw [ih (by omega) (by omega) _ (by omega),ih (by omega) (by omega) _ (by omega)]
      grind

omit [DecidableEq F] in
theorem laterZero (d : Draws F) (b : DataBlock) (j : PairIndex)
    (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 8) (k : Nat) (hk : k < 2^(16-n)) :
    dot (testPair d b j) (msg d n k) = 0 := by
  apply propagateZero d _ _ n lo hi k hk
  intro i hi
  simp only [foldWords,scaleDot,appendDot,(testInput d b j i hi).1,(testInput d b j i hi).2]
  split <;> grind

def AfterFirst (d : Draws F) (g : Z F → F) :=
  ∀ b j, g (testPair d b j) = 0

omit [DecidableEq F] in
theorem messageAfter (d : Draws F) (m : Z F → F) (hm : InRows (List.ofFn (messages d)) m) :
    AfterFirst d m := by
  intro b j
  apply hm.2
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact laterZero d b j 8 (by decide) (by decide) i.val i.isLt

#print axioms laterZero

end Layer.Direct.Witness
