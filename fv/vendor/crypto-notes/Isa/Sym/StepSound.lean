import Isa.Sym.UseSound
/-! # Soundness of symbolic steps and runs -/
namespace Isa.Sym
open Core X86

def accAddr (sym : Sym → W) (nx : W) (s : State) : Option Access → W
  | some x => x.addr.eval sym nx s.reg (fun _ => 0)
  | none => 0

def accLd (s : State) (a : W) : Option Access → Nat → W
  | some x => if x.load then s.mem.word a x.size else fun _ => 0
  | none => fun _ => 0

def accMem (s : State) (a : W) (ev : E → W) : Option Access → Mem
  | some x => if x.store.isEmpty then s.mem else s.mem.write a x.size (x.store.map ev)
  | none => s.mem

def accAligned (a : W) : Option Access → Bool
  | some x => a.toNat % x.align == 0
  | none => true

def accEvent (rip a : W) (lk : List W) : Option Access → Event
  | some x => ⟨rip, a, x.size, !x.store.isEmpty, lk⟩
  | none => ⟨rip, 0, 0, false, lk⟩

def nextRip (nx : W) (ev : E → W) : Next → W
  | .fall => nx
  | .jump t => ev t
  | .branch c t => if ev c = 0 then nx else ev t

theorem micro_step_eq (μ : Micro) (sym : Sym → W) (nx : W) (u : Loc → W) (s : State) :
    μ.step sym nx u s =
      let a := accAddr sym nx s μ.acc
      let ev := E.eval sym nx s.reg (accLd s a μ.acc)
      if accAligned a μ.acc && (μ.require.map ev).all (· != 0) then
        some (⟨setAll s.reg (μ.sets.map (fun p => (p.1, ev p.2)) ++ μ.undef.map (fun l => (l, u l))),
          accMem s a ev μ.acc, nextRip nx ev μ.next⟩, accEvent s.rip a (μ.leaks.map ev) μ.acc)
      else none := by
  obtain ⟨acc, sets, undef, leaks, require, next⟩ := μ
  cases acc <;> cases next <;> rfl

theorem splitAddr_sound {g : Cfg} {i regs B e b off a B'} (h : splitAddr g i regs B e = some (b, off, a, B')) :
    Bld.le B B' ∧ ∀ F (cx : Ctx) r0 r, g.Ok cx → RegRel cx r0 regs r → B'.Holds F cx.σ →
      e.eval cx.env.sym (cx.env.sym (.code (i + 1))) r (fun _ => 0) = cx.β b + off + a.eval cx.σ := by
  unfold splitAddr at h
  split at h
  case h_2 => cases h
  rename_i x y z
  have l1 := evalE_le g i regs [] x B
  have l2 := evalE_le g i regs [] y (evalE g i regs [] x B).2
  have s1 := fun F cx r0 r G R => evalE_sound (F := F) (g := g) (i := i) (cx := cx) (r0 := r0) (regs := regs) (r := r) G R (ldIs_nil cx) x B
  have s2 := fun F cx r0 r G R => evalE_sound (F := F) (g := g) (i := i) (cx := cx) (r0 := r0) (regs := regs) (r := r) G R (ldIs_nil cx) y
    (evalE g i regs [] x B).2
  simp only [] at h
  split at h
  · rename_i ex
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨k1, k2⟩ := toAtom_sound hr
    refine ⟨Bld.le_trans l1 (Bld.le_trans l2 k1), fun F cx r0 r G R H => ?_⟩
    have H2 := k1.2 _ _ H
    have a1 := s1 F cx r0 r G R (l2.2 _ _ H2)
    rw [ex] at a1
    simp only [E.eval, Op.eval]
    rw [show _ = _ from a1, k2 F cx _ H (s2 F cx r0 r G R H2)]
  · rename_i ey _
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨k1, k2⟩ := toAtom_sound hr
    refine ⟨Bld.le_trans l1 (Bld.le_trans l2 k1), fun F cx r0 r G R H => ?_⟩
    have H2 := k1.2 _ _ H
    have a2 := s2 F cx r0 r G R H2
    rw [ey] at a2
    simp only [E.eval, Op.eval]
    rw [show _ = _ from a2, k2 F cx _ H (s1 F cx r0 r G R (l2.2 _ _ H2)), BitVec.add_comm]
  · cases h

theorem findIndex_le (g a) (B : Bld) : B.le (findIndex g a B).2 := by
  unfold findIndex
  split
  · exact Bld.le_refl _
  · simp only []
    split
    · rename_i r e
      exact Bld.le_trans (mkOp_le ..) (Bld.le_trans (mkOp_le ..) (toAtom_sound (a := r.1) (b' := r.2) e).1)
    · exact Bld.le_refl _

theorem loadRows_sound {m : SMem} {b size s} : ∀ {n o B rows B'}, loadRows m b size s n o B = some (rows, B') →
    Bld.le B B' ∧ rows.length = n ∧ ∀ F (cx : Ctx) rs m0 mem, SMem.Rel cx rs m0 m mem → B'.Holds F cx.σ →
      (∀ q, q < n → accOk rs b (o + s * q) size false = true) → ∀ q, q < n → ∀ j,
        ((rows.getD q []).getD j (.c 0)).Is cx (mem.word (addr cx.β b (o + s * q)) size j)
  | 0, _, _, _, _, e => by cases e; exact ⟨Bld.le_refl _, rfl, fun _ _ _ _ _ _ _ _ _ h => nomatch h⟩
  | n + 1, o, B, rows, B', e => by
    simp only [loadRows] at e
    split at e
    · cases e
    rename_i ws B1 e1
    split at e
    · cases e
    rename_i rows1 B2 e2
    cases e
    obtain ⟨l2, len, ih⟩ := loadRows_sound e2
    refine ⟨Bld.le_trans (SMem.load_le e1) l2, by simp [len], fun F cx rs m0 mem R H A q hq j => ?_⟩
    cases q with
    | zero => exact SMem.load_sound R (A 0 hq) e1 (l2.2 _ _ H) j
    | succ q =>
      have e : ∀ q, o + s + s * q = o + s * (q + 1) := fun q => by rw [Nat.mul_succ]; omega
      have := ih F cx rs m0 mem R H (fun q hq => e q ▸ A (q + 1) (by omega)) q (by omega) j
      rwa [e] at this

theorem selWords_le (q rows) : ∀ n j (B : Bld), B.le (selWords q rows n j B).2
  | 0, _, _ => Bld.le_refl _
  | n + 1, j, B => Bld.le_trans (mkSel_le ..) (selWords_le q rows n (j + 1) _)

theorem selWords_sound {F} {cx : Ctx} {q rows u} {f : Nat → W} (hq : SV.Is cx q u) (hu : u.toNat < rows.length)
    (hf : ∀ j, ((rows.getD u.toNat []).getD j (.c 0)).Is cx (f j))
    (hr : ∀ i j, ∃ w, ((rows.getD i []).getD j (.c 0)).Is cx w) :
    ∀ n j (B : Bld), (selWords q rows n j B).2.Holds F cx.σ → ∀ t, t < n →
      ((selWords q rows n j B).1.getD t (.c 0)).Is cx (f (j + t))
  | n + 1, j, B, H, 0, _ => by
    have e : ∀ i, (rows.map (·.getD j (.c 0))).getD i (.c 0) = (rows.getD i []).getD j (.c 0) := fun i => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rows[i]? <;> rfl
    have := mkSel_sound (F := F) (f := fun i => if i = u.toNat then f j else (hr i j).choose)
      ((selWords_le q rows n (j + 1) _).2 _ _ H) hq fun i => by
        rw [e]
        split
        · rename_i c; exact c ▸ hf j
        · exact (hr i j).choose_spec
    rw [ite_eq_left rfl] at this
    exact this
  | n + 1, j, B, H, t + 1, ht => by
    have := selWords_sound (F := F) hq hu hf hr n (j + 1) _ H t (by omega)
    rwa [Nat.add_assoc, Nat.add_comm 1] at this

theorem selWords_length (q rows) : ∀ n j (B : Bld), (selWords q rows n j B).1.length = n
  | 0, _, _ => rfl
  | n + 1, j, _ => congrArg (· + 1) (selWords_length q rows n (j + 1) _)

theorem loadEntry_sound {g : Cfg} {m x b off a q s k n B ld B'} (e : loadEntry g m x b off a q s k n B = some (ld, B')) :
    Bld.le B B' ∧ x.load = true ∧ x.store.isEmpty = true ∧ ∀ F (cx : Ctx) m0 mem, g.Ok cx → SMem.Rel cx g.rs m0 m mem →
      B'.Holds F cx.σ → ∃ o, cx.β b + off + a.eval cx.σ = addr cx.β b o ∧ accOk g.rs b o x.size false = true ∧
        (addr cx.β b o).toNat % x.align = 0 ∧ LdIs cx ld (mem.word (addr cx.β b o) x.size) := by
  unfold loadEntry at e
  split at e
  case isFalse => cases e
  rename_i ok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := ok
  simp only [] at e
  split at e
  · cases e
  rename_i B6 e6
  split at e
  · cases e
  rename_i rows B7 e7
  obtain ⟨rfl, rfl⟩ : (selWords (.cat q) rows ((x.size + 7) / 8) 0 B7).1 = ld ∧
      (selWords (.cat q) rows ((x.size + 7) / 8) 0 B7).2 = B' := by
    rw [Option.some.inj e]; exact ⟨rfl, rfl⟩
  obtain ⟨l6, s6⟩ := addAsserts_sound e6
  obtain ⟨l7, len, s7⟩ := loadRows_sound e7
  have l8 := selWords_le (.cat q) rows ((x.size + 7) / 8) 0 B7
  refine ⟨Bld.le_trans (mkOp_le ..) <| Bld.le_trans (mkOp_le ..) <| Bld.le_trans (mkOp_le ..) <| Bld.le_trans (mkOp_le ..) <|
    Bld.le_trans (mkOp_le ..) <| Bld.le_trans l6 <| Bld.le_trans l7 l8, c1, c2, fun F cx m0 mem G M H => ?_⟩
  have H7 := l8.2 _ _ H
  have H6 := l7.2 _ _ H7
  have H5 := l6.2 _ _ H6
  have H4 := (mkOp_le ..).2 _ _ H5
  have H3 := (mkOp_le ..).2 _ _ H4
  have H2 := (mkOp_le ..).2 _ _ H3
  have H1 := (mkOp_le ..).2 _ _ H2
  have nil := SMem.nilOk cx.β
  have hq : SV.Is cx (.cat q) (catEval cx.σ q) := rfl
  have ha : SV.Is cx (.ofAtom a) (a.eval cx.σ) := by cases a <;> rfl
  have z : SV.Is cx (.c 0) 0 := rfl
  have t1 := mkOp_sound nil H1 hq (show SV.Is cx (.c s) s from rfl) z
  have t2 := mkOp_sound nil H2 t1 (show SV.Is cx (.c k) k from rfl) z
  have t3 := mkOp_sound nil H3 ha t2 z
  have t4 := mkOp_sound nil H4 t3 z z
  have t5 := mkOp_sound nil H5 hq (show SV.Is cx (.c (BitVec.ofNat 64 n)) _ from rfl) z
  have as := s6 F cx [_, _] H6 ⟨t4, t5, trivial⟩
  generalize catEval cx.σ q = u at *
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Op.eval, W.ofBool] at as
  have h1 : a.eval cx.σ = u * s + k := by
    have : a.eval cx.σ ^^^ (u * s + k) = 0 := by
      refine Decidable.byContradiction fun c => as.1 ?_
      simp only [c, decide_false]; rfl
    exact BitVec.xor_eq_zero_iff.1 this
  have h2 : u.toNat < n := by
    have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    refine Decidable.byContradiction fun c => as.2 ?_
    simp only [hn, c, decide_false]; rfl
  have big := accFast_sound G c8
  have sub : ∀ t, t < n → accOk g.rs b ((off + k).toNat + s.toNat * t) x.size false = true := fun t ht =>
    accOk_sub big (by omega) (by have := Nat.mul_le_mul_left s.toNat (show t ≤ n - 1 by omega); omega)
  have ea : cx.β b + off + a.eval cx.σ = addr cx.β b ((off + k).toNat + s.toNat * u.toNat) := by
    rw [h1, ← addr_add, addr_toNat, BitVec.ofNat_mul]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.mul_comm s u]; ac_rfl
  refine ⟨_, ea, sub _ h2, ?_, fun j => ?_⟩
  · obtain ⟨r, hr, rb, _, r2, _⟩ := accOk_iff.1 (sub _ h2)
    have nw := G.nowrap r hr
    rw [rb] at nw
    have al := alignOk_sound G.al c6
    rw [← addr_toNat, addr_val (by omega)] at al
    rw [addr_val (by omega), ← Nat.add_assoc, Nat.add_mod, al, Nat.mul_mod, c5]
    simp
  · have rows_ := s7 F cx g.rs m0 mem M H7 sub
    by_cases hj : j < (x.size + 7) / 8
    · have := selWords_sound (F := F) hq (len ▸ h2) (rows_ _ h2) (fun i j => by
        by_cases c : i < n
        · exact ⟨_, rows_ i c j⟩
        · exact ⟨0, by rw [List.getD_eq_getElem?_getD (l := rows), List.getElem?_eq_none (by omega)]; rfl⟩) _ 0 B7 H j hj
      rwa [Nat.zero_add] at this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [selWords_length]; omega)]
      show _ = (0 : W)
      rw [word_eq_rd, show min 8 (x.size - 8 * j) = 0 by omega]
      rfl

theorem doAccess_sound {g : Cfg} {i regs m lk B acc ld m' lk' B'}
    (e : doAccess g i regs m lk B acc = some (ld, m', lk', B')) :
    Bld.le B B' ∧ (∀ a ∈ lk, a ∈ lk') ∧ ∃ A : (Nat → W) → (Nat → W) → W, Only lk' A ∧ ∀ F (cx : Ctx) r0 m0 (s : State), g.Ok cx → Lay cx.β g.rs →
      RegRel cx r0 regs s.reg → SMem.Rel cx g.rs m0 m s.mem → B'.Holds F cx.σ →
      accAddr cx.env.sym (cx.env.sym (.code (i + 1))) s acc = A cx.β cx.σ ∧ accAligned (A cx.β cx.σ) acc = true ∧
      LdIs cx ld (accLd s (A cx.β cx.σ) acc) ∧
      SMem.Rel cx g.rs m0 m' (accMem s (A cx.β cx.σ)
        (E.eval cx.env.sym (cx.env.sym (.code (i + 1))) s.reg (accLd s (A cx.β cx.σ) acc)) acc) ∧
      ∀ rip lk, Event.Safe cx.β g.rs (accEvent rip (A cx.β cx.σ) lk acc) := by
  cases acc with
  | none =>
    cases e
    exact ⟨Bld.le_refl _, fun _ h => h, fun _ _ => 0, fun _ _ _ _ => rfl, fun _ cx _ _ _ _ _ _ R _ => ⟨rfl, rfl, ldIs_nil cx, R, fun _ _ => Or.inl rfl⟩⟩
  | some x =>
    simp only [doAccess] at e
    split at e
    · split at e
      · cases e
      rename_i ld1 a B1 e1
      cases e
      unfold doIndexed at e1
      split at e1
      · cases e1
      rename_i b off a0 B0 e0
      simp only [] at e1
      split at e1
      · cases e1
      rename_i e2
      cases e1
      obtain ⟨l0, s0⟩ := splitAddr_sound e0
      obtain ⟨l1, c1, c2, s2⟩ := loadEntry_sound e2
      have l2 := Bld.le_trans (findIndex_le ..) l1
      refine ⟨Bld.le_trans l0 l2, fun _ h => List.mem_cons_of_mem _ h, fun β σ => β b + off + a.eval σ,
        fun β σ τ h => by simp only [h a (List.mem_cons_self ..)], fun F cx r0 m0 s G L R M H => ?_⟩
      obtain ⟨o, k1, k2, k3, k4⟩ := s2 F cx m0 s.mem G M H
      refine ⟨s0 F cx r0 _ G R (l2.2 _ _ H), ?_, ?_, ?_, fun rip lk => ?_⟩
      · simp only [accAligned, beq_iff_eq, k1, k3]
      · simp only [accLd, c1, ite_true, k1]; exact k4
      · simp only [accMem, c2, ite_true]; exact M
      · exact accOk_safe (o := o) (by simpa only [accEvent, c2, Bool.not_true] using k2) k1
    rename_i b off B1 e1
    split at e
    · cases e
    rename_i ld1 B2 e2
    split at e
    · cases e
    rename_i m3 B3 e3
    cases e
    unfold evalAddr at e1
    split at e1
    case h_2 => cases e1
    rename_i b0 off0 B0 e0
    split at e1
    case isFalse => cases e1
    rename_i ok
    cases e1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
    have l1 : Bld.le B B1 := by have := evalE_le g i regs [] x.addr B; rwa [e0] at this
    have l2 : Bld.le B1 B2 := by
      unfold doLoad at e2
      split at e2
      · exact SMem.load_le e2
      · cases e2; exact Bld.le_refl _
    have l3 : Bld.le B2 B' := by
      unfold doStore at e3
      split at e3
      · cases e3; exact Bld.le_refl _
      · exact Bld.le_trans (evalList_le ..) (SMem.store_le e3)
    refine ⟨Bld.le_trans l1 (Bld.le_trans l2 l3), fun _ h => h, fun β _ => β b + off, fun _ _ _ _ => rfl, fun F cx r0 m0 s G L R M H => ?_⟩
    have ok := And.intro ok.1 (ok.2.imp_right (accFast_sound G))
    have H2 := l3.2 _ _ H
    have H1 := l2.2 _ _ H2
    have ha : accAddr cx.env.sym (cx.env.sym (.code (i + 1))) s (some x) = cx.β b + off := by
      have := evalE_sound (F := F) (i := i) G R (ldIs_nil cx) x.addr B (by rw [e0]; exact H1)
      rw [e0] at this
      exact this
    have hld : LdIs cx ld (accLd s (cx.β b + off) (some x)) := by
      unfold doLoad at e2
      simp only [accLd]
      split at e2
      · rename_i hx
        rw [ite_eq_left hx]
        rcases ok.2 with k | k
        · simp [hx] at k
        · intro j
          have := SMem.load_sound M (accOk_read k) e2 H2 j
          rwa [addr_toNat] at this
      · rename_i hx
        cases e2
        rw [ite_eq_right hx]
        exact ldIs_nil cx
    refine ⟨ha, ?_, hld, ?_, fun rip lk => ?_⟩
    · simp only [accAligned, beq_iff_eq]; exact alignOk_sound G.al ok.1
    · unfold doStore at e3
      simp only [accMem]
      split at e3
      · rename_i hx
        cases e3
        rw [ite_eq_left hx]; exact M
      · rename_i hx
        rw [ite_eq_right hx]
        rcases ok.2 with k | k
        · exact absurd k.1.2 hx
        · have hx' : (!x.store.isEmpty) = true := by simpa using hx
          rw [hx'] at k
          have := SMem.store_sound L M k
            (evalList_sound (F := F) (i := i) G R hld x.store B2 ((SMem.store_le e3).2 _ _ H)).getD e3 H
          rwa [addr_toNat] at this
    · rcases ok.2 with k | k
      · exact Or.inl k.1.1
      · exact accOk_safe (o := off.toNat) k (addr_toNat ..).symm

theorem doNext_sound {g : Cfg} {i regs ld lk path B nx v lk' path' B'}
    (e : doNext g i regs ld lk path B nx = some (v, lk', path', B')) :
    Bld.le B B' ∧ (∀ a ∈ lk, a ∈ lk') ∧ ∀ F (cx : Ctx) r0 r f, g.Ok cx → RegRel cx r0 regs r → LdIs cx ld f →
      B'.Holds F cx.σ → v.Is cx (nextRip (cx.env.sym (.code (i + 1)))
        (E.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f) nx) := by
  cases nx with
  | fall => cases e; exact ⟨Bld.le_refl _, fun _ h => h, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | jump t =>
    cases e
    exact ⟨evalE_le .., fun _ h => h, fun _ _ _ _ _ G R L H => evalE_sound G R L t B H⟩
  | branch c t =>
    simp only [doNext] at e
    split at e
    · rename_i w B1 e1
      have l1 : Bld.le B B1 := by have := evalE_le g i regs ld c B; rwa [e1] at this
      have s1 : ∀ F (cx : Ctx) r0 r f, g.Ok cx → RegRel cx r0 regs r → LdIs cx ld f → B1.Holds F cx.σ →
          E.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f c = w := by
        intro F cx r0 r f G R L H
        have := evalE_sound (F := F) (i := i) G R L c B (by rw [e1]; exact H)
        rw [e1] at this
        exact this
      split at e
      · rename_i w0
        cases e
        refine ⟨l1, fun _ h => h, fun F cx r0 r f G R L H => ?_⟩
        simp only [nextRip, s1 F cx r0 r f G R L H, w0, ite_true]; rfl
      · rename_i w0
        cases e
        refine ⟨Bld.le_trans l1 (evalE_le ..), fun _ h => h, fun F cx r0 r f G R L H => ?_⟩
        simp only [nextRip, s1 F cx r0 r f G R L ((evalE_le ..).2 _ _ H), w0, ite_false]
        exact evalE_sound G R L t _ H
    · rename_i vc B1 _ e1
      have l1 : Bld.le B B1 := by have := evalE_le g i regs ld c B; rwa [e1] at this
      have s1 : ∀ F (cx : Ctx) r0 r f, g.Ok cx → RegRel cx r0 regs r → LdIs cx ld f → B1.Holds F cx.σ →
          vc.Is cx (E.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f c) := by
        intro F cx r0 r f G R L H
        have := evalE_sound (F := F) (i := i) G R L c B (by rw [e1]; exact H)
        rw [e1] at this
        exact this
      split at e
      · rename_i a B2 pth ea
        cases e
        obtain ⟨l2, s2⟩ := toAtom_sound ea
        refine ⟨Bld.le_trans l1 (Bld.le_trans l2 (Bld.le_trans (Bld.le_push _ _) (evalE_le ..))),
          fun _ h => List.mem_cons_of_mem _ h, fun F cx r0 r f G R L H => ?_⟩
        have H3 := (evalE_le ..).2 _ _ H
        have H2 := (Bld.le_push _ _).2 _ _ H3
        have k := s2 F cx _ H2 (s1 F cx r0 r f G R L (l2.2 _ _ H2))
        have n : a.eval cx.σ ≠ 0 := H3.push.2
        rw [k] at n
        simp only [nextRip, n, ite_false]
        exact evalE_sound G R L t _ H
      · rename_i a B2 pth ea
        cases e
        obtain ⟨l2, s2⟩ := toAtom_sound ea
        refine ⟨Bld.le_trans l1 (Bld.le_trans l2 (Bld.le_trans (Bld.le_push _ _) (Bld.le_push _ _))),
          fun _ h => List.mem_cons_of_mem _ h, fun F cx r0 r f G R L H => ?_⟩
        have H3 := (Bld.le_push _ _).2 _ _ H
        have H2 := (Bld.le_push _ _).2 _ _ H3
        have k := s2 F cx _ H2 (s1 F cx r0 r f G R L (l2.2 _ _ H2))
        have n : cx.σ B2.next ≠ 0 := H.push.2
        have d : cx.σ B2.next = W.ofBool (a.eval cx.σ = 0) := H3.push.1
        have z : a.eval cx.σ = 0 := by
          apply Classical.byContradiction
          intro c
          apply n
          rw [d, decide_eq_false c]; rfl
        rw [k] at z
        simp only [nextRip, z, ite_true]; rfl
      · cases e

theorem run_one {env : Env} {u : Nat → Loc → W} {s s' e} (h : step env (u 0) s = some (s', e)) :
    run env 1 u s = some (s', [e]) := by
  simp only [run, h]

theorem doLeaks_sound (env : Env) {g : Cfg} {i regs ld μ lk B lk' B'} (e : doLeaks g i regs ld μ lk B = some (lk', B')) :
    Bld.le B B' ∧ (∀ a ∈ lk, a ∈ lk') ∧ ∃ L, Only lk' L ∧ ∀ F (cx : Ctx) r0 r f, cx.env = env → g.Ok cx →
      RegRel cx r0 regs r → LdIs cx ld f → (μ.acc = none → f = fun _ => 0) → B'.Holds F cx.σ →
      μ.leaks.map (E.eval cx.env.sym (cx.env.sym (.code (i + 1))) r f) = L cx.β cx.σ := by
  unfold doLeaks at e
  split at e
  · rename_i r e1
    cases e
    obtain ⟨l, k, L, o, s⟩ := addLeaks_sound env e1
    exact ⟨Bld.le_trans (evalList_le ..) l, k, L, o, fun F cx r0 r f he G R hl _ H =>
      s F cx _ he H (evalList_sound G R hl μ.leaks B (l.2 _ _ H))⟩
  · split at e
    · rename_i x ha hx
      obtain ⟨⟨b, off, a, B1⟩, hr, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      obtain ⟨l, s⟩ := splitAddr_sound hr
      refine ⟨l, fun _ h => List.mem_cons_of_mem _ h, fun β σ => [β b + off + a.eval σ],
        fun β σ τ h => by simp only [h a (List.mem_cons_self ..)], fun F cx r0 r f _ G R _ hf H => ?_⟩
      rw [hx, hf ha, List.map_singleton, s F cx r0 r G R H]
    · cases e

theorem stepMicro_sound {env : Env} {g : Cfg} {F : Calls} {i ins μ} {S S' : St} (G : g.WF env F)
    (hr : S.rip = .code i) (hi : g.p.code[i]? = some ins) (hs : sem ins = some μ)
    (e : stepMicro g i μ S = some S') : Follows env g F S S' := by
  unfold stepMicro at e
  split at e
  · cases e
  rename_i ld m lk1 B1 e1
  split at e
  · cases e
  rename_i out B2 e2
  split at e
  · cases e
  rename_i out' e3
  split at e
  · cases e
  rename_i lk B4 e4
  simp only [] at e
  split at e
  · cases e
  rename_i B4' e4'
  split at e
  · cases e
  rename_i rip lk' path B5 e5
  cases e
  obtain ⟨l1, k1, A, o1, s1⟩ := doAccess_sound e1
  obtain ⟨l2, s2⟩ := evalSets_sound e2
  have l3 := Bld.le_refl B2
  obtain ⟨l4, k4, Lk, o4, s4⟩ := doLeaks_sound env e4
  obtain ⟨l5', k5, s5⟩ := doNext_sound e5
  obtain ⟨l6, s6⟩ := addAsserts_sound e4'
  have l7 := evalList_le g i S.regs ld μ.require B4
  have l5 := Bld.le_trans l7 (Bld.le_trans l6 l5')
  refine ⟨Bld.le_trans l1 (Bld.le_trans l2 (Bld.le_trans l3 (Bld.le_trans l4 l5))), fun a h => k5 a (k4 a (k1 a h)),
    fun β σ => [accEvent (env.sym (.code i)) (A β σ) (Lk β σ) μ.acc], ?_, fun cx s0 s u he L D H R => ?_⟩
  · intro β σ τ h
    simp only [o4.mono k5 β σ τ h, (o1.mono k4).mono k5 β σ τ h]
  · subst he
    have ok := G.ok L
    have H4 := l5.2 _ _ H
    have H3 := l4.2 _ _ H4
    have H2 := l3.2 _ _ H3
    have H1 := l2.2 _ _ H2
    obtain ⟨a1, a2, a3, a4, a5⟩ := s1 F cx _ _ s ok (G.rs ▸ L.lay) R.regs R.mem H1
    have rip0 : s.rip = cx.env.sym (.code i) := by have := R.rip; rw [hr] at this; exact this
    have lk0 := s4 F cx _ _ _ rfl ok R.regs a3 (fun h => by rw [h]; rfl) H4
    have st : step cx.env (u 0) s = μ.step cx.env.sym (cx.env.sym (.code (i + 1))) (u 0) s := by
      simp only [step, rip0, G.loaded i ins hi, hs]
    have H6 := l5'.2 _ _ H
    have rq := s6 F cx _ H6 (evalList_sound ok R.regs a3 μ.require B4 (l6.2 _ _ H6))
    rw [micro_step_eq] at st
    simp only [a1, a2, rq, Bool.and_self, ite_true, lk0, setAll_append, rip0] at st
    refine ⟨1, _, run_one st, ⟨s5 F cx _ _ _ ok R.regs a3 H,
      setUndef_sound (u 0) e3 (s2 F cx _ _ _ _ ok R.regs a3 H2 R.regs), a4, R.code⟩, ?_⟩
    intro ev hev
    rw [List.mem_singleton.1 hev]
    exact a5 _ _

theorem pickUse_mem {g S u} : ∀ {l : List Use}, pickUse g S l = some u → u ∈ l
  | [], h => by cases h
  | a :: t, h => by
    simp only [pickUse] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (pickUse_mem h)

theorem findUse_valid {env : Env} {g : Cfg} {F : Calls} {S i u} (G : g.WF env F) (h : findUse g S i = some u) :
    u.Valid env g.p F := by
  unfold findUse at h
  split at h
  · rename_i l hl; exact G.uses i l hl u (pickUse_mem h)
  · cases h

theorem stepS_sound {env : Env} {g : Cfg} {F : Calls} {S S' : St} (G : g.WF env F)
    (e : stepS g S = some S') : Follows env g F S S' := by
  unfold stepS at e
  split at e
  case h_2 => cases e
  rename_i i hr
  split at e
  · rename_i u hu
    split at e
    · rename_i k
      exact stepUse_sound G (findUse_valid G hu) (k ▸ hr) e
    · cases e
  · split at e
    · cases e
    rename_i ins hi
    split at e
    · cases e
    rename_i μ hs
    exact stepMicro_sound G hr (G.code i ▸ hi) hs e

theorem run_append (env : Env) : ∀ (n m : Nat) (u : Nat → Loc → W) (s s1 s2 : State) (t1 t2 : List Event),
    run env n u s = some (s1, t1) → run env m (fun t => u (t + n)) s1 = some (s2, t2) →
      run env (m + n) u s = some (s2, t1 ++ t2)
  | 0, _, _, _, _, _, _, _, h, k => by cases h; exact k
  | n + 1, m, u, s, s1, s2, t1, t2, h, k => by
    simp only [run] at h
    split at h
    · cases h
    rename_i s' ev e1
    split at h
    · cases h
    rename_i s'' es e2
    cases h
    have := run_append env n m (fun t => u (t + 1)) s' s1 s2 es t2 e2 k
    show run env (m + n + 1) u s = _
    simp only [run, e1, this, List.cons_append]

theorem Follows.refl (env : Env) (g : Cfg) (F : Calls) (S : St) : Follows env g F S S :=
  ⟨Bld.le_refl _, fun _ h => h, fun _ _ => [], fun _ _ _ _ => rfl,
    fun _ _ s _ _ _ _ _ R => ⟨0, s, rfl, R, fun _ h => nomatch h⟩⟩

theorem Follows.trans {env : Env} {g : Cfg} {F : Calls} {S1 S2 S3 : St} (h : Follows env g F S1 S2)
    (k : Follows env g F S2 S3) : Follows env g F S1 S3 := by
  obtain ⟨l1, k1, T1, o1, s1⟩ := h
  obtain ⟨l2, k2, T2, o2, s2⟩ := k
  refine ⟨Bld.le_trans l1 l2, fun a h => k2 a (k1 a h), fun β σ => T1 β σ ++ T2 β σ, ?_,
    fun cx s0 s u he L D H R => ?_⟩
  · intro β σ τ h
    simp only [o1.mono k2 β σ τ h, o2 β σ τ h]
  · obtain ⟨n, s', r1, R1, a1⟩ := s1 cx s0 s u he L D (l2.2 _ _ H) R
    obtain ⟨m, s'', r2, R2, a2⟩ := s2 cx s0 s' (fun t => u (t + n)) he L D H R1
    exact ⟨m + n, s'', run_append env n m u s s' s'' _ _ r1 r2, R2,
      fun e he => (List.mem_append.1 he).elim (a1 e) (a2 e)⟩

theorem runS_sound {env : Env} {g : Cfg} {F : Calls} (G : g.WF env F) :
    ∀ {n : Nat} {S S' : St}, runS g n S = some S' → Follows env g F S S'
  | 0, S, _, e => by cases e; exact Follows.refl ..
  | n + 1, S, S', e => by
    simp only [runS] at e
    split at e
    · cases e
    · rename_i S1 e1
      exact (stepS_sound G e1).trans (runS_sound G e)

theorem forget_rel {cx rs m0 m} {G : Guard} {b} : ∀ {n k sm}, SMem.Rel cx rs m0 sm m → SMem.Rel cx rs m0 (G.forget b n k sm) m
  | 0, _, _, R => R
  | n + 1, k, sm, R => by
    simp only [Guard.forget]
    split
    · rename_i c f e
      refine forget_rel ⟨fun b' k' c' f' h => ?_, R.frame, fun b' k' v h => ?_, fun b' k' h => ?_⟩
      · rw [SMem.raw_put] at h
        split at h
        · rename_i q
          cases h
          obtain ⟨rfl, rfl⟩ := q
          obtain ⟨w, h1, h2⟩ := R.bytes _ _ c f e
          exact ⟨w, h1, fun r hr j hj hh hn => h2 r hr j hj hh fun x => hn (List.mem_append_right _ x)⟩
        · exact R.bytes _ _ _ _ h
      · rw [SMem.raw_put] at h
        split at h
        · rename_i q
          cases h
          obtain ⟨rfl, rfl⟩ := q
          exact R.flag _ _ c e
        · exact R.flag _ _ _ h
      · rw [SMem.getCell_put]
        split
        · rfl
        · exact R.present _ _ h
    · exact forget_rel R

theorem prepare_follows (env : Env) (g : Cfg) (F : Calls) (G : Guard) (S : St) : Follows env g F S (G.prepare g S) := by
  unfold Guard.prepare
  repeat' split
  all_goals first
    | exact Follows.refl ..
    | exact ⟨Bld.le_refl _, fun _ h => h, fun _ _ => [], fun _ _ _ _ => rfl,
        fun _ _ s _ _ _ _ _ R => ⟨0, s, rfl, ⟨R.rip, R.regs, forget_rel R.mem, R.code⟩, fun _ h => nomatch h⟩⟩

theorem pickAt_spec {g S u μ} : ∀ {l : List Use}, pickAt g S l = some (u, μ) →
    u ∈ l ∧ μ = basesOf g u S ∧ layoutOk g.p g.c u.c μ = true
  | [], h => by cases h
  | a :: t, h => by
    simp only [pickAt] at h
    split at h
    all_goals
      rename_i e
      split at h
      · rename_i k
        cases h
        exact ⟨List.mem_cons_self .., e.symm, (Bool.and_eq_true_iff.1 k).2⟩
      · exact (pickAt_spec h).imp_left (List.mem_cons_of_mem _)

theorem guardWith_fst {S S' G f x} (e : guardWith S S' G f = some x) : x.1 = S' := by
  unfold guardWith at e
  repeat' split at e
  all_goals first | (cases e; rfl) | cases e

theorem stepP_sound {env : Env} {g : Cfg} {F : Calls} (W : g.WF env F) {S G x} (e : stepP g S G = some x) :
    Follows env g F S x.1 := by
  unfold stepP at e
  split at e
  case h_2 => cases e
  rename_i i hr
  split at e
  · rename_i u μ hu
    obtain ⟨l, hl, hp⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨m, rfl, ok⟩ := pickAt_spec hp
    split at e
    · rename_i k
      split at e
      · cases e
      · rename_i S' e1
        rw [guardWith_fst e]
        exact stepUse_sound W (W.uses i l hl u m) (k ▸ hr) (by rw [stepUse, ite_eq_left ok]; exact e1)
    · cases e
  · split at e
    · cases e
    rename_i ins hi
    split at e
    · cases e
    rename_i μ hs
    split at e
    · cases e
    rename_i S' e1
    rw [guardWith_fst e]
    exact stepMicro_sound W hr (W.code i ▸ hi) hs e1

theorem runG_sound {env : Env} {g : Cfg} {F : Calls} (W : g.WF env F) :
    ∀ {n : Nat} {S G x}, runG g n S G = some x → Follows env g F S x.1
  | 0, S, _, _, e => by cases e; exact Follows.refl ..
  | n + 1, S, G, x, e => by
    simp only [runG] at e
    split at e
    · cases e
    · rename_i y e1
      refine Follows.trans ?_ (runG_sound W e)
      unfold stepG at e1
      split at e1
      · rename_i e2; cases e1; exact stepP_sound W e2
      · exact (prepare_follows ..).trans (stepP_sound W e1)

end Isa.Sym
