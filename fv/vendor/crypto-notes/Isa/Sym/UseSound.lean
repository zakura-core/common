import Isa.Sym.UseLemmas
/-! # Soundness of applying a contract -/
namespace Isa.Sym
open Core X86

theorem allIs_map {cx : Ctx} {f : Nat → SV} {h : Nat → W} (k : ∀ i, (f i).Is cx (h i)) :
    ∀ l : List Nat, AllIs cx (l.map f) (l.map h)
  | [] => trivial
  | i :: l => ⟨k i, allIs_map k l⟩

theorem stepUse_sound {env : Env} {g : Cfg} {F : Calls} {u : Use} {S S' : St} (G : g.WF env F)
    (hu : u.Valid env g.p F) (hr : S.rip = .code u.c.entry) (e : stepUse g u S = some S') :
    Follows env g F S S' := by
  simp only [stepUse, stepUseAt] at e
  generalize basesOf g u S = μ at e
  split at e
  case isFalse => cases e
  rename_i hl
  split at e
  · cases e
  rename_i a B1 e1
  split at e
  · cases e
  rename_i args B2 e2
  split at e
  · cases e
  rename_i lk B3 e3
  split at e
  · cases e
  rename_i regs e4
  split at e
  · cases e
  rename_i m B5 e5
  cases e
  obtain ⟨T, hT⟩ := hu
  obtain ⟨l2, s2⟩ := argAtoms_sound e2
  obtain ⟨l3, sub, L, hL, s3⟩ := addLeaks_sound env e3
  have l1 := matchPre_le e1
  have l4 := Bld.le_push B3 (.app u.f args u.nOut)
  have l5 := putCells_le e5
  refine ⟨Bld.le_trans l1 (Bld.le_trans l2 (Bld.le_trans l3 (Bld.le_trans l4 l5))), sub,
    fun β σ => T (μ.β g.p.data.length β) (L β σ), fun β σ τ k => by simp only [hL β σ τ k], ?_⟩
  intro cx s0 s orc he Lay D H R
  subst he
  have H4 := l5.2 _ _ H
  have H3 := l4.2 _ _ H4
  have H2 := l3.2 _ _ H3
  have H1 := l2.2 _ _ H2
  have Rm := R.mem
  rw [G.rs] at Rm e5
  obtain ⟨x, hx, hp⟩ := matchPre_list R.code G.nData hl R.regs Rm e1 H1
  have hargs : args.map (·.eval cx.σ) = x.take u.nArg := by simpa using s2 F cx x H2 hx
  obtain ⟨sat, ok⟩ := H4.push
  simp only [Stmt.Sat, Stmt.Ok, hargs] at sat ok
  have hrip : s.rip = cx.env.sym (.code u.c.entry) := by have := R.rip; rwa [hr] at this
  obtain ⟨n, s', hrun, post, safe⟩ := hT (μ.β g.p.data.length cx.β) x s orc (layoutOk_sound hl Lay)
    ⟨hrip, μ.dataIn (Rm.data G.regions Lay.lay D), hp⟩ ok
  have hpub : u.c.pub.map (x.getD · 0) = L cx.β cx.σ :=
    s3 F cx _ rfl H3 (allIs_map (fun i => by
      cases ei : a.get i with
      | none => trivial
      | some v => exact (hx i v ei).2) _)
  rw [hpub] at hrun safe
  have pv : ∀ {v w}, Val.Is cx.env (μ.β g.p.data.length cx.β) x (F.fn u.f (x.take u.nArg)) v w →
      (postVal g.nData μ a B3.next u.nOut v).Is cx w := fun h => postVal_sound R.code hx sat (G.nData ▸ h)
  refine ⟨n, s', hrun, ⟨pv post.rip, ?_, ?_, R.code⟩, fun ev hev => G.rs ▸ layoutOk_safe hl (safe ev hev)⟩
  · exact postRegs_sound e4 R.regs (fun k v hv => pv (post.places _ hv)) post.regs
  · show SMem.Rel cx g.rs s0.mem m s'.mem
    rw [G.rs]
    refine putCells_sound Lay.lay Rm (fun y hy => ?_) (fun ad => ?_) e5 H
    · obtain ⟨b, k, w⟩ := y
      obtain ⟨v, hv, rfl⟩ := mem_postCells.1 hy
      obtain ⟨w, iw, cw⟩ := post.places _ hv
      exact ⟨w, pv iw, cw⟩
    · rcases post.mem ad with h | ⟨r, hr, _, o, hh, ea, v, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, o, hh, ea, _, mem_postCells.2 ⟨v, hv, rfl⟩⟩

end Isa.Sym
