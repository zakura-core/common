import Hinoki.Advance

/-! Enter at the indexed load. Neither the old limbs nor the scaled index
are inputs to these theorems. They come from the actual load sequence. -/
namespace Hinoki.Iteration
open Isa Isa.Core Machine

def events (base p : W) := Load.events base p ++ Branch.events base

structure Inspected (s t : State) (base : W) (i : Fin 128) : Prop where
  pc : t.rip = Branch.exitPC base (weight s.mem (s.reg 4) i)
  mem : t.mem = s.mem
  scaled : t.reg 8 = BitVec.ofNat 64 (16 * i.val)
  loaded : t.reg 6 ++ t.reg 7 = weight t.mem (t.reg 4) i
  frame : ∀ r : Loc, r ∉ [6,7,8,9,Loc.cf,Loc.zf,Loc.sf,Loc.of] → t.reg r = s.reg r

theorem inspect (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x9e)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val) :
    ∃ t, runM X86.fetch .standard 7 u s = some (t, events base (address (s.reg 4) i)) ∧
      Inspected s t base i := by
  obtain ⟨v, l, post⟩ := Load.correct s u base i hm pc idx
  obtain ⟨t, b, exit, mem, reg⟩ := Branch.correct v (fun j => u (j+4)) base
    (by rw [post.mem]; exact hm) post.pc
  refine ⟨t, Link.runM_append l b, ?_, mem.trans post.mem, ?_, ?_, ?_⟩
  · rw [exit, post.value, post.mem, post.frame 4 (by decide)]
  · rw [reg 8 (by decide), post.index]
  · rw [reg 6 (by decide), reg 7 (by decide), post.value, mem, reg 4 (by decide)]
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h6,h7,h8,h9,cf,zf,sf,ofl⟩ := h
    rw [reg r (by simp [h9,cf,zf,sf,ofl]), post.frame r (by simp [h6,h7,h8,cf,zf,sf,ofl])]

def zeroEvents (base p : W) := events base p ++ Advance.events base p

theorem zero (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x9e)
    (fits : base.toNat + 372 ≤ 2^64)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (sep : Apart base 372 (s.reg 4) 2048)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val)
    (z : weight s.mem (s.reg 4) i = 0) :
    ∃ t, runM X86.fetch .standard 19 u s = some (t, zeroEvents base (address (s.reg 4) i)) ∧
      Advance.Post s t base i := by
  obtain ⟨v, test, post⟩ := inspect s u base i hm pc idx
  have enter : v.rip = base + 0x70 := by rw [post.pc, Branch.exitPC, ite_eq_left z]
  have sp := post.frame 4 (by decide)
  obtain ⟨t, tailRun, endPost⟩ := Advance.correct v (fun j => u (j+7)) base i
    (by rw [post.mem]; exact hm) enter fits (by rw [sp]; exact stack) (by rw [sp]; exact sep)
    ((post.frame 2 (by decide)).trans idx) post.scaled post.loaded
  rw [sp] at tailRun
  refine ⟨t, Link.runM_append test tailRun, endPost.pc, endPost.index, ?_, ?_, ?_, endPost.mapped⟩
  · intro r h
    exact (endPost.registers r h).trans (post.frame r fun hr => h (List.mem_cons_of_mem _ hr))
  · simpa only [sp, post.mem] using endPost.row
  · simpa only [sp, post.mem] using endPost.frame

end Hinoki.Iteration
