import Hinoki.DotDispatch

/-! AVX2 dot product dispatch through VZEROUPPER and CALL.
The short helper returns at the start of reduction. The wide helper
returns to the jump immediately before the short path. -/
namespace Hinoki.DotHelperCall
open Isa Isa.Core Machine

private def upper : List (Loc × E) :=
  (List.range 16).flatMap fun r => (List.range 6).map fun l => (Loc.v r (l+2), E.c 0)

private theorem untouched (r : Loc) (hr : r < 32) (reg : Loc → W) (writes : List (Loc × W))
    (hi : ∀ p ∈ writes, 32 ≤ p.1) : setAll reg writes r = reg r := by
  induction writes generalizing reg with
  | nil => rfl
  | cons a rest ih =>
    have ha := hi a (by simp)
    rw [setAll, ih _ (fun p h => hi p (by simp [h]))]
    exact ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hr ha))

private theorem keep (s : State) (nx : W) (u : Loc → W) (r : Loc) (hr : r < 32) :
    (update s nx u upper []).reg r = s.reg r := by
  apply untouched r hr
  simp only [List.map_nil, List.append_nil, List.mem_map, upper, List.mem_flatMap]
  rintro _ ⟨_, ⟨k, _, l, _, rfl⟩, rfl⟩
  change 32 ≤ 32 + 8*k + (l+2)
  omega

private def Site (a : Nat) (target : W → W) : Prop :=
  ∃ d : W, Scan.Decodes Dot.image a 3 (regs upper) ∧
    Scan.Decodes Dot.image (a+3) 5 (X86.pushWord .next (.jump (.add .next (.c d)))) ∧
    ∀ b, b + BitVec.ofNat 64 (a+8) + d = target b

private theorem short : Site 0x4b AddPairs128.entry := by
  refine ⟨0xffffffffffeef10d, by decide +kernel, by decide +kernel, ?_⟩
  intro b
  rw [BitVec.add_assoc, AddPairs128.entry, BitVec.sub_eq_add_neg]; rfl

private theorem wide : Site 0x41 AddPairs256.entry := by
  refine ⟨0xffffffffffeef287, by decide +kernel, by decide +kernel, ?_⟩
  intro b
  rw [BitVec.add_assoc, AddPairs256.entry, BitVec.sub_eq_add_neg]; rfl

def events (b sp : W) (a : Nat) :=
  [quiet (b + BitVec.ofNat 64 a), Prologue.store (b + BitVec.ofNat 64 (a+3)) (sp-8)]

structure Post (target ret : W) (s t : State) : Prop where
  pc : t.rip = target
  sp : t.reg 4 = s.reg 4 - 8
  returnWord : t.mem.word (s.reg 4-8) 8 0 = ret
  kept : ∀ r : Loc, r < 32 → r ∉ [4,Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r
  frame : ∀ p, ¬ Within p (s.reg 4-8) 8 → t.mem p = s.mem p

private theorem transfer {a : Nat} {target : W → W} (site : Site a target)
    (bmi1 : Bool) (b : W) (s : State) (u : Choices)
    (hm : Dot.image.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (room : 8 ≤ (s.reg 4).toNat) :
    ∃ t, Scan.run bmi1 2 u s = some (t, events b (s.reg 4) a) ∧
      Post (target b) (b + BitVec.ofNat 64 (a+8)) s t := by
  obtain ⟨d, clear, call, dest⟩ := site
  let v := update s (b + BitVec.ofNat 64 (a+3)) (u 0) upper []
  let t : State := ⟨fun r => if r = 4 then s.reg 4-8 else v.reg r,
    s.mem.write (s.reg 4-8) 8 [b + BitVec.ofNat 64 (a+8)], target b⟩
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet (b + BitVec.ofNat 64 a)]) := by
    refine Scan.atOffset bmi1 rfl clear hm pc ?_
    change some (v, quiet s.rip) = _
    rw [pc]
  have two : Scan.step bmi1 (u 1) v =
      some (t,[Prologue.store (b + BitVec.ofNat 64 (a+3)) (s.reg 4-8)]) := by
    refine Scan.atOffset bmi1 rfl call (base := b) hm rfl ?_
    simp only [X86.pushWord, Micro.step, Nat.mod_one]
    change some ((⟨fun r => if r = 4 then v.reg 4-8 else v.reg r,
      s.mem.write (v.reg 4-8) 8 [b + BitVec.ofNat 64 (a+8)],
      b + BitVec.ofNat 64 (a+8) + d⟩ : State),
      Prologue.store (b + BitVec.ofNat 64 (a+3)) (v.reg 4-8)) = _
    have sp : v.reg 4 = s.reg 4 := keep _ _ _ 4 (by decide)
    rw [sp, dest]
  refine ⟨t, ?_, rfl, rfl, Prologue.read_same _ _ _, ?_, ?_⟩
  · rw [Scan.run, one]
    simp only [bind, Option.bind, Scan.run, two, pure]
    rfl
  · intro r small out
    have ne : r ≠ 4 := fun h => out (by rw [h]; simp)
    change (if r = 4 then s.reg 4-8 else v.reg r) = _
    rw [ite_eq_right ne]
    exact keep _ _ _ _ small
  · intro p hp
    exact Prologue.write_out _ _ _ _ (by
      rw [BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega) hp

def site (n : W) : Nat := if n.toNat < 2 then 0x4b else 0x41
def helper (n : W) := if n.toNat < 2 then AddPairs128.entry else AddPairs256.entry

theorem correct (bmi1 : Bool) (b : W) (s : State) (u : Choices)
    (hm : Dot.image.In b s.mem) (pc : s.rip = b + 0x3b)
    (room : 8 ≤ (s.reg 4).toNat) :
    let a := site (s.reg 2)
    ∃ t, Scan.run bmi1 4 u s = some (t, DotDispatch.events b 0x3b ++ events b (s.reg 4) a) ∧
      Post (helper (s.reg 2) b) (b + BitVec.ofNat 64 (a+8)) s t := by
  intro a
  obtain ⟨v, branch, atSite, mem, kept⟩ := DotDispatch.avx2 bmi1 b s u hm pc
  have selected : Site a (helper (s.reg 2)) := by
    unfold a site helper
    split
    · exact short
    · exact wide
  have sp := kept 4 (by decide)
  obtain ⟨t, last, post⟩ := transfer selected bmi1 b v (fun j => u (j+2))
    (mem.symm ▸ hm) atSite (by rw [sp]; exact room)
  rw [sp] at last
  refine ⟨t, Scan.append branch last, post.pc, post.sp.trans (by rw [sp]), ?_, ?_, ?_⟩
  · rw [← sp]; exact post.returnWord
  · intro r small ok
    exact (post.kept r small ok).trans (kept r (fun h => ok (List.mem_cons_of_mem _ h)))
  · intro p hp
    rw [post.frame p (by rw [sp]; exact hp), mem]

end Hinoki.DotHelperCall
