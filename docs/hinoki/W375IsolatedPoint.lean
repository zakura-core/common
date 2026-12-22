/- Separate a nonzero point from arbitrary contributions at the other points. -/
import W375AllLanes
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide novel

theorem isolatedLanes (bits : Nat → F) (reg : RegularBasis bits) (x : F)
    (high : ¬Below bits 11 x) (ys : List F) (cap : ys.length ≤ 39) (away : x ∉ ys)
    (f g : Z F → F) (rest : LaneMoments bits ys g) (b : Nat) (hb : b < 2)
    (term : ∀ l : Fin 16, l.val%2 = b → ∃ a : F, a ≠ 0 ∧ ∀ k < 4096,
      valueAt f l k = novel bits x 12 k * a + valueAt g l k) : EightLanes f := by
  let pick := fun j : Fin 8 => (⟨2*j.val+b,by omega⟩ : Fin 16)
  refine ⟨(List.finRange 8).map pick,?_,by simp,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro a c ne e
    simp only [pick,Fin.ext_iff] at e
    exact ne (Fin.ext (by omega))
  intro l hl
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨a,nz,eq⟩ := term (pick j) (by simp only [pick]; omega)
  obtain ⟨S,hs,traceG⟩ := rest (pick j)
  let T := fun u : F → F => u x * a + S u
  have ht : Moments (x::ys) T := by
    constructor
    · intro k u v; unfold T; rw [hs.lin]; grind
    · intro u hu; unfold T
      rw [hu x (by simp),hs.zero u (fun y hy => hu y (List.mem_cons_of_mem _ hy))]; grind
  apply Classical.byContradiction
  intro no
  have zero (i : Nat) (hi : i < 2^6) : T (fun y => novel bits y 12 (2^6*2+i)) = 0 := by
    apply Classical.byContradiction
    intro n
    apply no
    refine ⟨2^6*2+i,by omega,by omega,?_⟩
    rw [eq _ (by omega),traceG _ (by omega)]
    exact n
  have hit := chunkUnique bits reg (x::ys) 6 (by decide) (by simp only [List.length_cons]; omega)
    T ht 2 zero (fun y => if y = x then 1 else 0)
  unfold T at hit
  rw [hs.zero _ (by
    intro y hy
    have ne : y ≠ x := fun e => away (e ▸ hy)
    rw [ite_eq_right ne]; grind)] at hit
  have := productNZ (novelNZ bits reg x high 12 (by decide) (2^6*2)) nz
  simp only [ite_true] at hit
  grind


-- Both DEEP halves can occur. On the chosen parity only its own weight matters.
def Separated (bits : Nat → F) (d : Draws F) (f : Z F → F) :=
  let s := wide bits d (fun _ => 0)
  ∃ (ys : List F) (g : Z F → F), ys.length ≤ 39 ∧ InRows (selectedRows bits d ys) g ∧
    ((∃ i a, (d.pins i)^16 ∉ ys ∧ a ≠ 0 ∧
      ∀ z, f z = a * dot z (s.pins i).row + g z) ∨
     (∃ (j m : Fin 12) (a c : F), j.val%2 ≠ m.val%2 ∧
      (sample d 0 (j.val/2))^8 ∉ ys ∧ a ≠ 0 ∧
      ∀ z, f z = a * dot z (s.deep₁ 0 j).row + c * dot z (s.deep₁ 0 m).row + g z))

omit [DecidableEq F] [IsCharP F 2] in
theorem highBase (bits : Nat → F) (x : F) (n : Nat) (pos : 0 < n)
    (high : ¬Below bits 11 (x^n)) : x ≠ 0 := by
  intro e; apply high
  cases n with
  | zero => omega
  | succ n =>
    rw [Semiring.pow_succ,e,show (0:F)^n * 0 = 0 by grind]
    exact highZero bits 0 (m:=0) rfl 11 (by decide)

theorem separatedLanes (bits : Nat → F) (reg : RegularBasis bits) (d : Draws F)
    (out : ¬OuterException bits d) (f : Z F → F) (h : Separated bits d f) :
    EightLanes f := by
  obtain ⟨ys,g,cap,hg,term⟩ := h
  have rest := inLaneSpan bits ys _ (selectedMoments bits d ys) g hg
  rcases term with ⟨i,a,away,nz,eq⟩|⟨j,m,a,c,par,away,nz,eq⟩
  · have high : ¬Below bits 11 ((d.pins i)^16) :=
      fun low => out (.inl ⟨i,List.mem_finRange _,.inl low⟩)
    apply isolatedLanes bits reg _ high ys cap away f g rest 0 (by decide)
    intro l _
    refine ⟨a*(d.pins i)^l.val,productNZ nz (powerNZ (highBase bits _ _ (by decide) high) _),?_⟩
    intro k hk
    have u := pinValue bits d i l k hk
    simp only [valueAt] at u ⊢
    rw [eq,u]; grind
  · have high : ¬Below bits 11 ((sample d 0 (j.val/2))^8) := by
      intro low
      apply out
      exact .inr ⟨⟨j.val/2%6,by omega⟩,List.mem_finRange _,low⟩
    apply isolatedLanes bits reg _ high ys cap away f g rest (j.val%2) (by omega)
    intro l hl
    refine ⟨a*(sample d 0 (j.val/2))^(l.val/2),
      productNZ nz (powerNZ (highBase bits _ _ (by decide) high) _),?_⟩
    intro k hk
    have u := deepValue bits d j l k hk
    have v := deepValue bits d m l k hk
    rw [ite_eq_left hl] at u
    rw [ite_eq_right (by omega)] at v
    simp only [valueAt] at u ⊢
    simp only [valueAt] at v
    rw [eq,u,v]; grind

#print axioms separatedLanes

end Layer.Direct.Witness
