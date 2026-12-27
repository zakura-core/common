import Isa.Sym.EvalSound
/-! # The reserved bases can be given their values, as contracts don't name them -/
namespace Isa.Sym
open Core X86

/-- `Valid` for addresses that give the reserved bases their values. -/
def ValidC (env : Env) (p : Program) (c : Contract) (f : List W → List W) (P : List W → Prop) : Prop :=
  ∃ T : (Nat → W) → List W → List Event,
    ∀ β x s u, CodeOk env β → Layout env p c β → c.Pre env p β x s → P x →
      ∃ n s', run env n u s = some (s', T β (c.pub.map (x.getD · 0))) ∧
        c.Post env p β x (f x) s s' ∧
        ∀ e ∈ T β (c.pub.map (x.getD · 0)), Event.Safe β (c.all p) e

def withCode (env : Env) (β : Nat → W) : Nat → W :=
  fun b => if b < codeBase then β b else env.sym (.code (b - codeBase))

theorem withCode_ok (env : Env) (β : Nat → W) : CodeOk env (withCode env β) := fun i => by
  simp only [withCode]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

section
variable {env : Env} {β γ : Nat → W} (h : ∀ b, b < codeBase → γ b = β b)
include h

theorem val_congr {x y v w} (k : smallVal v = true) (hv : Val.Is env β x y v w) : Val.Is env γ x y v w := by
  cases v with
  | ptr b o => simp only [Val.Is] at hv ⊢; rw [hv, h b (by simpa [smallVal] using k)]
  | _ => exact hv

theorem addr_congr {b} (k : b < codeBase) (o : Nat) : addr γ b o = addr β b o := by simp only [addr, h b k]

theorem place_congr {rs : List Region} {x y s e} (hr : ∀ r ∈ rs, r.base < codeBase) (k : smallVal e.2 = true)
    (hv : Place.Is env β rs x y s e) : Place.Is env γ rs x y s e := by
  obtain ⟨pl, v⟩ := e
  cases pl with
  | reg l => exact val_congr h k hv
  | cell b j =>
    obtain ⟨w, h1, h2⟩ := hv
    exact ⟨w, val_congr h k h1, fun r m i hi hh => by
      rw [addr_congr h (hh.1 ▸ hr r m)]; exact h2 r m i hi hh⟩
end

theorem ValidC.valid {env p c f P} (V : ValidC env p c f P) (k : small p c = true) : Valid env p c f P := by
  simp only [small, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at k
  obtain ⟨⟨⟨⟨⟨kd, kr⟩, ka⟩, kp⟩, kq⟩, ke⟩ := k
  have dlt : ∀ j d, p.data[j]? = some d → j < codeBase := fun j d e =>
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 e).1 kd
  have all : ∀ r ∈ c.all p, r.base < codeBase := fun r m => by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, d, e, rfl⟩ := dataRegions_mem m
      simpa using dlt i d e
    · exact kr r m
  obtain ⟨T, hT⟩ := V
  refine ⟨fun β => T (withCode env β), fun β x s u L Pr hP => ?_⟩
  have h : ∀ b, b < codeBase → withCode env β b = β b := fun b hb => ite_eq_left hb
  have h' : ∀ b, b < codeBase → β b = withCode env β b := fun b hb => (h b hb).symm
  obtain ⟨n, s', hr, po, sf⟩ := hT (withCode env β) x s u (withCode_ok env β)
    ⟨fun j d e => by rw [h j (dlt j d e)]; exact L.data j d e,
     fun r m => by rw [h _ (all r m)]; exact L.nowrap r m,
     fun a m => by rw [h _ (ka a m)]; exact L.align a m,
     fun r m r' m' => by rw [h _ (all r m), h _ (all r' m')]; exact L.sep r m r' m'⟩
    ⟨Pr.rip, fun j d e o ho => by rw [addr_congr h (dlt j d e)]; exact Pr.data j d e o ho,
     fun e m => place_congr h all (kp e m) (Pr.places e m)⟩ hP
  refine ⟨n, s', hr, ⟨val_congr h' ke po.rip, fun e m => place_congr h' all (kq e m) (po.places e m), po.regs,
    fun a => ?_⟩, fun e m => ?_⟩
  · rcases po.mem a with q | ⟨r, m, w, o, hh, ea, q⟩
    · exact Or.inl q
    · exact Or.inr ⟨r, m, w, o, hh, by rw [ea, addr_congr h (kr r m)], q⟩
  · rcases sf e m with q | ⟨r, m, o, q1, q2, q3, q4⟩
    · exact Or.inl q
    · exact Or.inr ⟨r, m, o, q1, q2, by rw [q3, addr_congr h (all r m)], q4⟩

end Isa.Sym
