import Hinoki.Kernel

/-! The exit path of `accumulate_shifted`. At +0x163, RSP points to the
2 KiB weight array. Immediately above it are five saved registers and the
caller's return address. All offsets below are relative to this RSP. -/
namespace Hinoki.Epilogue
open Isa Isa.Core Machine

private def releaseSet : List (Loc × E) :=
  let v := E.add (.reg 4) (.c 0x800)
  (4, v) :: X86.addFlags 64 (.reg 4) (.c 0x800) (.c 0) v

private def pop (r : Loc) : Micro :=
  { acc := some { addr := .reg 4, size := 8, load := true },
    sets := [(4, .add (.reg 4) (.c 8)), (r, .m 0)], leaks := [.m 0] }

private def ret : Micro :=
  { acc := some { addr := .reg 4, size := 8, load := true },
    sets := [(4, .add (.reg 4) (.c 8))], next := .jump (.m 0) }

private theorem release : decode Kernel.image 0x163 = some (regs releaseSet, 7) := by decide +kernel
private theorem rbx : decode Kernel.image 0x16a = some (pop 3, 1) := by decide +kernel
private theorem r12 : decode Kernel.image 0x16b = some (pop 12, 2) := by decide +kernel
private theorem r13 : decode Kernel.image 0x16d = some (pop 13, 2) := by decide +kernel
private theorem r14 : decode Kernel.image 0x16f = some (pop 14, 2) := by decide +kernel
private theorem r15 : decode Kernel.image 0x171 = some (pop 15, 2) := by decide +kernel
private theorem returnAddr : decode Kernel.image 0x173 = some (ret, 1) := by decide +kernel

/-- The standard observer reveals each popped value via its reload rule.
RET also reads the stack, but has no reload leak in this model. -/
def reload (m : Mem) (pc p : W) : Event := ⟨pc, p, 8, false, [m.word p 8 0]⟩

def retEvent (pc p : W) : Event := ⟨pc, p, 8, false, []⟩

def events (base sp : W) (m : Mem) :=
  [quiet (base+0x163), reload m (base+0x16a) (sp+0x800), reload m (base+0x16b) (sp+0x808),
   reload m (base+0x16d) (sp+0x810), reload m (base+0x16f) (sp+0x818),
   reload m (base+0x171) (sp+0x820), retEvent (base+0x173) (sp+0x828)]

private def popped (s : State) (nx p : W) (r : Loc) : State :=
  ⟨setAll s.reg [(4, p+8), (r, s.mem.word p 8 0)], s.mem, nx⟩

private theorem popStep {s : State} {u : Choices} {a n : Nat} {r : Loc} {p base : W}
    {es : List Event} {P : State → Prop}
    (inst : decode Kernel.image a = some (pop r, n))
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (ptr : s.reg 4 = p)
    (k : Runs (popped s (base + BitVec.ofNat 64 (a+n)) p r) (fun i => u (i+1)) es P) :
    Runs s u (reload s.mem (base + BitVec.ofNat 64 a) p :: es) P := by
  refine cons ?_ k
  rw [stepAt rfl inst hm pc, ← ptr, ← pc]
  simp only [pop, Micro.step, Nat.mod_one]
  rfl

private def returned (s : State) (p : W) : State :=
  ⟨setAll s.reg [(4, p+8)], s.mem, s.mem.word p 8 0⟩

private theorem retStep {s : State} {u : Choices} {p base : W} {P : State → Prop}
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x173)
    (ptr : s.reg 4 = p) (k : P (returned s p)) :
    Runs s u [retEvent (base + 0x173) p] P := by
  refine cons (t := returned s p) ?_ ⟨_, rfl, k⟩
  rw [stepAt rfl returnAddr hm pc, ← ptr, ← pc]
  simp only [ret, Micro.step, Nat.mod_one]
  rfl

structure Post (s t : State) : Prop where
  pc : t.rip = s.mem.word (s.reg 4 + 0x828) 8 0
  sp : t.reg 4 = s.reg 4 + 0x830
  rbx : t.reg 3 = s.mem.word (s.reg 4 + 0x800) 8 0
  r12 : t.reg 12 = s.mem.word (s.reg 4 + 0x808) 8 0
  r13 : t.reg 13 = s.mem.word (s.reg 4 + 0x810) 8 0
  r14 : t.reg 14 = s.mem.word (s.reg 4 + 0x818) 8 0
  r15 : t.reg 15 = s.mem.word (s.reg 4 + 0x820) 8 0
  mem : t.mem = s.mem
  registers : ∀ r : Loc, r ∉ [3,4,12,13,14,15,Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r

/-- The epilogue reads the current stack. Proving that the words still hold
the caller's values is a separate invariant of the function body. -/
theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x163) :
    ∃ t, runM X86.fetch .standard 7 u s = some (t, events base (s.reg 4) s.mem) ∧ Post s t := by
  change Runs s u (events base (s.reg 4) s.mem) (Post s)
  unfold events
  rw [← pc]
  apply regStep rfl release hm pc
  refine popStep (base := base) rbx hm rfl rfl ?_
  refine popStep (base := base) r12 hm rfl (BitVec.add_assoc (s.reg 4) 0x800 8) ?_
  refine popStep (base := base) r13 hm rfl (BitVec.add_assoc (s.reg 4) 0x808 8) ?_
  refine popStep (base := base) r14 hm rfl (BitVec.add_assoc (s.reg 4) 0x810 8) ?_
  refine popStep (base := base) r15 hm rfl (BitVec.add_assoc (s.reg 4) 0x818 8) ?_
  refine retStep (base := base) hm rfl (BitVec.add_assoc (s.reg 4) 0x820 8) ?_
  refine ⟨rfl, BitVec.add_assoc (s.reg 4) 0x828 8, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h3,h4,h12,h13,h14,h15,cf,ofl,zf,sf⟩ := h
  simp only [returned, popped, update, releaseSet, X86.addFlags, X86.zs, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, setAll, h3, h4, h12, h13, h14, h15,
    cf, ofl, zf, sf, ite_false]

/-- Reconcile the offsets with the prologue. The body must preserve the
saved words, the return address and the two unspilled callee-saved locations. -/
theorem Post.restore {entry s t : State} (exit : Post s t)
    (sp : s.reg 4 = entry.reg 4 - 2088)
    (savedBX : s.mem.word (entry.reg 4 - 40) 8 0 = entry.reg 3)
    (saved12 : s.mem.word (entry.reg 4 - 32) 8 0 = entry.reg 12)
    (saved13 : s.mem.word (entry.reg 4 - 24) 8 0 = entry.reg 13)
    (saved14 : s.mem.word (entry.reg 4 - 16) 8 0 = entry.reg 14)
    (saved15 : s.mem.word (entry.reg 4 - 8) 8 0 = entry.reg 15)
    (addr : s.mem.word (entry.reg 4) 8 0 = entry.mem.word (entry.reg 4) 8 0)
    (bp : s.reg 5 = entry.reg 5) (mx : s.reg .mxcsr = entry.reg .mxcsr) :
    t.rip = entry.mem.word (entry.reg 4) 8 0 ∧ t.reg 4 = entry.reg 4 + 8 ∧
    ∀ l, l ∈ calleeSaved → t.reg l = entry.reg l := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exit.pc, sp, BitVec.sub_add_cancel, addr]
  · rw [exit.sp, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  · intro l h
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
    rw [BitVec.sub_eq_add_neg] at savedBX saved12 saved13 saved14 saved15
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [exit.rbx, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact savedBX
    · exact (exit.registers _ (by decide)).trans bp
    · rw [exit.r12, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact saved12
    · rw [exit.r13, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact saved13
    · rw [exit.r14, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact saved14
    · rw [exit.r15, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact saved15
    · exact (exit.registers _ (by decide)).trans mx

end Hinoki.Epilogue
