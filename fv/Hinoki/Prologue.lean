import Hinoki.Kernel

/-! Entry of the linked AVX2 kernel through +0x1e, stopping before the
indirect call. Five pushes save the callee-saved registers. SUB reserves a
2048-byte local row without writing it. The four MOVs set up the call and
keep the two other kernel arguments in RBX and R14. -/
namespace Hinoki.Prologue
open Isa Isa.Core Machine

private theorem p15 : decode Kernel.image 0 = some (X86.pushWord (.reg 15) .fall, 2) := by decide +kernel
private theorem p14 : decode Kernel.image 2 = some (X86.pushWord (.reg 14) .fall, 2) := by decide +kernel
private theorem p13 : decode Kernel.image 4 = some (X86.pushWord (.reg 13) .fall, 2) := by decide +kernel
private theorem p12 : decode Kernel.image 6 = some (X86.pushWord (.reg 12) .fall, 2) := by decide +kernel
private theorem pb : decode Kernel.image 8 = some (X86.pushWord (.reg 3) .fall, 1) := by decide +kernel

private def reserve :=
  let x := E.sub (.reg 4) (.c 2048)
  (4, x) :: X86.subFlags 64 (.reg 4) (.c 2048) (.c 0) x

private theorem sub : decode Kernel.image 9 = some (regs reserve, 7) := by decide +kernel
private theorem b : decode Kernel.image 16 = some (regs [(3, .reg 2)], 3) := by decide +kernel
private theorem r14 : decode Kernel.image 19 = some (regs [(14, .reg 7)], 3) := by decide +kernel
private theorem di : decode Kernel.image 22 = some (regs [(7, .reg 4)], 3) := by decide +kernel
private theorem dx : decode Kernel.image 25 =
    some (regs [(2, (E.c 2048).ext 0 32)], 5) := by decide +kernel

private def pushed (s : State) (nx p : W) (r : Loc) : State :=
  ⟨fun i => if i = 4 then p else s.reg i, s.mem.write p 8 [s.reg r], nx⟩

def store (pc p : W) : Event := ⟨pc, p, 8, true, []⟩

private theorem push {a n : Nat} {r : Loc} {base : W} {s : State}
    (d : decode Kernel.image a = some (X86.pushWord (.reg r) .fall, n))
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (p : W) (addr : s.reg 4 - 8 = p) (u : Loc → W) :
    stepM X86.fetch .standard u s =
      some (pushed s (base + BitVec.ofNat 64 (a+n)) p r, store s.rip p) := by
  rw [stepAt rfl d hm pc, ← addr]
  simp only [X86.pushWord, Micro.step, Nat.mod_one]
  rfl

private theorem write_out (m : Mem) (p v a : W)
    (bound : p.toNat + 8 ≤ 2^64) (out : ¬ Within a p 8) :
    m.write p 8 [v] a = m a := by
  unfold Within at out
  exact ite_eq_right (by rw [BitVec.toNat_sub]; omega)

private theorem mapped {s : State} {base sp : W} {nx p : W} {r : Loc}
    (hm : Kernel.image.In base s.mem) (fits : base.toNat + 372 ≤ 2^64)
    (sep : Apart base 372 sp 2088) (stack : sp.toNat + 2088 ≤ 2^64)
    (lo : sp.toNat ≤ p.toNat) (hi : p.toNat + 8 ≤ sp.toNat + 2088) :
    Kernel.image.In base (pushed s nx p r).mem := by
  intro k v h
  have hk : k < Kernel.code.length := (List.getElem?_eq_some_iff.mp h).1
  rw [Kernel.layout.1] at hk
  refine (write_out _ _ _ _ (by omega) ?_).trans (hm k v h)
  unfold Apart at sep
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem read_same (m : Mem) (p v : W) : (m.write p 8 [v]).word p 8 0 = v := by
  apply Abi.eq_of_bytes
  intro j hj
  rw [← Abi.word_byte _ _ _ _ _ hj (by omega)]
  have e : p + BitVec.ofNat 64 (8 * 0 + j) - p = BitVec.ofNat 64 j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, Nat.zero_add]
  simp only [Mem.write, e, BitVec.toNat_ofNat]
  rw [ite_eq_left (by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)]

private theorem read_above (m : Mem) (p v q : W)
    (lo : p.toNat + 8 ≤ q.toNat) (bound : q.toNat + 8 ≤ 2^64) :
    (m.write p 8 [v]).word q 8 0 = m.word q 8 0 := by
  apply Abi.word_congr
  intro j hj _
  apply write_out _ _ _ _ (by omega)
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def events (base sp : W) : List Event := [
  store base (sp-8), store (base+2) (sp-16), store (base+4) (sp-24),
  store (base+6) (sp-32), store (base+8) (sp-40), quiet (base+9),
  quiet (base+16), quiet (base+19), quiet (base+22), quiet (base+25)]

structure Post (s t : State) (base : W) : Prop where
  pc : t.rip = base + 0x1e
  sp : t.reg 4 = s.reg 4 - 2088
  dst : t.reg 7 = t.reg 4
  src : t.reg 6 = s.reg 6
  count : t.reg 2 = 2048
  rbx : t.reg 3 = s.reg 2
  r14 : t.reg 14 = s.reg 7
  registers : ∀ r : Loc, r ∉ [2,3,4,7,14,Loc.cf,Loc.zf,Loc.sf,Loc.of] → t.reg r = s.reg r
  savedBX : t.mem.word (s.reg 4 - 40) 8 0 = s.reg 3
  saved12 : t.mem.word (s.reg 4 - 32) 8 0 = s.reg 12
  saved13 : t.mem.word (s.reg 4 - 24) 8 0 = s.reg 13
  saved14 : t.mem.word (s.reg 4 - 16) 8 0 = s.reg 14
  saved15 : t.mem.word (s.reg 4 - 8) 8 0 = s.reg 15
  frame : ∀ a, ¬ Within a (s.reg 4 - 40) 40 → t.mem a = s.mem a
  mapped : Kernel.image.In base t.mem

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base)
    (fits : base.toNat + 372 ≤ 2^64) (stack : 2088 ≤ (s.reg 4).toNat)
    (sep : Apart base 372 (s.reg 4 - 2088) 2088) :
    ∃ t, runM X86.fetch .standard 10 u s = some (t, events base (s.reg 4)) ∧ Post s t base := by
  let sp := s.reg 4
  have subNat (k : Nat) (hk : k ≤ 2088) :
      (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    change 2088 ≤ sp.toNat at stack
    omega
  have e8 : (sp - 8).toNat = sp.toNat - 8 := subNat 8 (by decide)
  have e16 : (sp - 16).toNat = sp.toNat - 16 := subNat 16 (by decide)
  have e24 : (sp - 24).toNat = sp.toNat - 24 := subNat 24 (by decide)
  have e32 : (sp - 32).toNat = sp.toNat - 32 := subNat 32 (by decide)
  have e40 : (sp - 40).toNat = sp.toNat - 40 := subNat 40 (by decide)
  have e2088 : (sp - 2088).toNat = sp.toNat - 2088 := subNat 2088 (by decide)
  change 2088 ≤ sp.toNat at stack
  change Apart base 372 (sp - 2088) 2088 at sep
  have limit : (sp - 2088).toNat + 2088 ≤ 2^64 := by omega
  let s1 := pushed s (base+2) (sp-8) 15
  let s2 := pushed s1 (base+4) (sp-16) 14
  let s3 := pushed s2 (base+6) (sp-24) 13
  let s4 := pushed s3 (base+8) (sp-32) 12
  let s5 := pushed s4 (base+9) (sp-40) 3
  have h1 : Kernel.image.In base s1.mem :=
    mapped hm fits sep limit (by omega) (by omega)
  have h2 : Kernel.image.In base s2.mem :=
    mapped (s := s1) h1 fits sep limit (by omega) (by omega)
  have h3 : Kernel.image.In base s3.mem :=
    mapped (s := s2) h2 fits sep limit (by omega) (by omega)
  have h4 : Kernel.image.In base s4.mem :=
    mapped (s := s3) h3 fits sep limit (by omega) (by omega)
  have h5 : Kernel.image.In base s5.mem :=
    mapped (s := s4) h4 fits sep limit (by omega) (by omega)
  -- Later pushes are below each saved word. Factor out those read
  -- equalities so the five saved registers can be checked independently.
  have w5 (q : W) (lo : (sp-40).toNat + 8 ≤ q.toNat) (hi : q.toNat + 8 ≤ 2^64) :
      s5.mem.word q 8 0 = s4.mem.word q 8 0 := read_above _ _ _ _ lo hi
  have w4 (q : W) (lo : (sp-32).toNat + 8 ≤ q.toNat) (hi : q.toNat + 8 ≤ 2^64) :
      s4.mem.word q 8 0 = s3.mem.word q 8 0 := read_above _ _ _ _ lo hi
  have w3 (q : W) (lo : (sp-24).toNat + 8 ≤ q.toNat) (hi : q.toNat + 8 ≤ 2^64) :
      s3.mem.word q 8 0 = s2.mem.word q 8 0 := read_above _ _ _ _ lo hi
  have w2 (q : W) (lo : (sp-16).toNat + 8 ≤ q.toNat) (hi : q.toNat + 8 ≤ 2^64) :
      s2.mem.word q 8 0 = s1.mem.word q 8 0 := read_above _ _ _ _ lo hi
  change Runs s u (events base sp) (fun t => Post s t base)
  have first := push p15 hm (pc.trans (BitVec.add_zero _).symm) (sp-8) rfl (u 0)
  rw [pc] at first
  apply cons first
  apply cons (push (s := s1) p14 h1 rfl (sp-16) (BitVec.sub_sub sp 8 8) (u 1))
  apply cons (push (s := s2) p13 h2 rfl (sp-24) (BitVec.sub_sub sp 16 8) (u 2))
  apply cons (push (s := s3) p12 h3 rfl (sp-32) (BitVec.sub_sub sp 24 8) (u 3))
  apply cons (push (s := s4) pb h4 rfl (sp-40) (BitVec.sub_sub sp 32 8) (u 4))
  apply regStep (s := s5) rfl sub h5 rfl
  refine regStep (base := base) rfl b ?_ rfl ?_
  · exact h5
  refine regStep (base := base) rfl r14 ?_ rfl ?_
  · exact h5
  refine regStep (base := base) rfl di ?_ rfl ?_
  · exact h5
  refine regStep (base := base) rfl dx ?_ rfl ?_
  · exact h5
  refine ⟨_, rfl, rfl, BitVec.sub_sub sp 40 2048, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h5⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h2,h3,h4,h7,h14,cf,zf,sf,ofl⟩ := h
    simp only [update, reserve, X86.subFlags, X86.zs, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, setAll, h2, h3, h4, h7, h14, cf, zf, sf, ofl, ite_false, s5, s4, s3, s2, s1, pushed]
  · exact read_same _ _ _
  · change s5.mem.word (sp-32) 8 0 = s.reg 12
    rw [w5 _ (by omega) (by omega)]
    exact read_same _ _ _
  · change s5.mem.word (sp-24) 8 0 = s.reg 13
    rw [w5 _ (by omega) (by omega), w4 _ (by omega) (by omega)]
    exact read_same _ _ _
  · change s5.mem.word (sp-16) 8 0 = s.reg 14
    rw [w5 _ (by omega) (by omega), w4 _ (by omega) (by omega), w3 _ (by omega) (by omega)]
    exact read_same _ _ _
  · change s5.mem.word (sp-8) 8 0 = s.reg 15
    rw [w5 _ (by omega) (by omega), w4 _ (by omega) (by omega),
      w3 _ (by omega) (by omega), w2 _ (by omega) (by omega)]
    exact read_same _ _ _
  · intro a out
    change ¬ Within a (sp-40) 40 at out
    unfold Within at out
    change s5.mem a = s.mem a
    simp only [s5, s4, s3, s2, s1, pushed]
    repeat rw [write_out _ _ _ _ (by omega) (by unfold Within; omega)]

end Hinoki.Prologue
