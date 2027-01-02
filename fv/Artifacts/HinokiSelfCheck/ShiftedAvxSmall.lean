import Artifacts.HinokiSelfCheck.ShiftedAvxSingle

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Pcl Single Spec.F128

/-- For an in-place multiplication, the completed prefix ends before
the final input. The same argument applies to a prefix of length zero. -/
theorem lastStore {s : State} {m : Mem} {b : W} {i : Nat}
    (room : Room avx2 b (s.reg 7) (s.reg 2) (s.reg 6).toNat)
    (written : Wide.Prefix s i m) (last : i + 1 = (s.reg 6).toNat) :
    Wide.Prefix s (s.reg 6).toNat
      (storeElement m (ptr (s.reg 2) i)
        (mul (loadElement m (ptr (s.reg 7) i)) (s.reg 9 ++ s.reg 8))) := by
  have lt : i < (s.reg 6).toNat := by omega
  have src : loadElement m (ptr (s.reg 7) i) = loadElement s.mem (ptr (s.reg 7) i) := by
    apply load_eq (room.input.limit lt)
    intro a ha
    apply written.frame
    rw [Within,room.input.addr lt] at ha
    unfold Within
    rcases room.separated with e | sep
    · rw [e] at ha
      omega
    · unfold Apart at sep
      omega
  have bound := room.output.limit lt
  refine ⟨Nat.le_refl _,?_,?_⟩
  · intro j hj
    by_cases eq : j = i
    · rw [eq,load_store,src]
    refine Eq.trans ?_ (written.result j (by omega))
    apply load_eq (room.output.limit hj)
    intro a ha
    apply store_out _ _ _ _ bound
    rw [Within,room.output.addr hj] at ha
    rw [Within,room.output.addr lt]
    omega
  · intro a ha
    rw [store_out _ _ _ _ bound (fun hin => ha (room.output.inside lt hin))]
    apply written.frame
    unfold Within at *
    omega

theorem preserved {r : Loc} (hr : Wide.Protected r) :
    r ∉ [0,1,Loc.cf,Loc.of,Loc.zf,Loc.sf] ∧ r < Loc.v 0 0 := by
  simp only [Wide.Protected,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide

def shortEvents (b src dst : W) (n : Nat) :=
  let test := [quiet (b+98),quiet (b+101)]
  if n = 0 then test else test ++ singleEvents b src dst

theorem short {s : State} {b : W} (hm : avx2.In b s.mem) (pc : s.rip = b+98)
    (room : Room avx2 b (s.reg 7) (s.reg 2) (s.reg 6).toNat)
    (small : (s.reg 6).toNat < 2) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi (shortEvents b (s.reg 7) (s.reg 2) (s.reg 6).toNat).length u s =
      some (t,shortEvents b (s.reg 7) (s.reg 2) (s.reg 6).toNat) ∧
      t.rip = (if (s.reg 6).toNat = 0 then b+579 else b+215) ∧
      Wide.Prefix s (s.reg 6).toNat t.mem ∧ Wide.Fixed s t := by
  obtain ⟨v,run,q,m,k⟩ := MulScalarInto.zeroCheck (a := 98) (n := 6) (d := 472) layout.x
    (by decide +kernel) (by decide +kernel) hm pc bmi u
  rw [pc] at run
  have fixed : Wide.Fixed s v := by
    intro r hr
    exact k r (fun h => (preserved hr).1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  unfold shortEvents
  by_cases e : (s.reg 6).toNat = 0
  · have z : s.reg 6 = 0 := BitVec.eq_of_toNat_eq e
    simp only [e,ite_true]
    rw [ite_eq_left z, BitVec.add_assoc] at q
    exact ⟨v,run,q,by rw [m]; exact Wide.empty s,fixed⟩
  · have z : s.reg 6 ≠ 0 := fun hx => e (by rw [hx]; rfl)
    simp only [ite_eq_right e]
    rw [ite_eq_right z, BitVec.add_assoc] at q
    obtain ⟨t,body,p,mem,kept⟩ := single (by rw [m]; exact hm) q
      (by rw [k 7 (by decide)]; exact room.input.aligned)
      (by rw [k 2 (by decide)]; exact room.output.aligned)
      bmi (fun i => u (i+2))
    rw [k 7 (by decide),k 2 (by decide)] at body mem
    rw [k 8 (by decide),k 9 (by decide),m] at mem
    refine ⟨t,Scan.append (n := 2) (k := 22) run body,p,?_,?_⟩
    · have p0 (x : W) : ptr x 0 = x := BitVec.add_zero x
      have post := lastStore room (Wide.empty s) (by omega)
      rw [p0,p0] at post
      rw [mem]
      exact post
    · intro r hr
      have h := preserved hr
      exact (kept r (fun eq => h.1 (List.mem_cons.mpr (.inl eq))) (.inl h.2)).trans (fixed r hr)

end Artifacts.HinokiSelfCheck.ShiftedAvx
