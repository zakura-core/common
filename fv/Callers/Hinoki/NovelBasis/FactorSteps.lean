import Callers.Hinoki.NovelBasis.Factor
import Spec.BinaryField.Commutative

/-! Auxiliary scan rules for the scalar and vector memory operands used by
both linked NovelBasis loops. -/
namespace Callers.Hinoki.NovelBasis.Factor
open Isa Isa.Core Machine Spec.F128 Kernels.BinaryField Kernels.BinaryField.X86

def indexed (r : Loc) (offset : W) := E.add (.reg 15) (.add (.reg r) (.c offset))
def slot (offset : W) := E.add (.reg 4) (.c offset)

def fetch (addr : E) (size align : Nat) (sets : List (Loc × E)) : Micro :=
  { acc := some { addr, size, align, load := true }, sets }

def fetchV (addr : E) (size align d high : Nat) :=
  fetch addr size align (Single.lanes d (.m 0) (.m high) (.c 0))

def fetchL (addr : E) (d : Nat) :=
  fetch addr 16 16 [(.v d 0,.m 0),(.v d 1,.m 1)]

def spill (off : W) (d : Nat) : Micro :=
  { acc := some { addr := slot off, size := 16, align := 16,
                  store := [.reg (.v d 0), .reg (.v d 1)] } }

def toggle (d : Loc) :=
  let v := E.xor (.reg d) (.m 0)
  fetch (indexed 14 8) 8 1 ((d,v) :: X86.logicFlags 64 v)

def mixBasis :=
  let lane := fun i => E.xor (.reg (.v 2 i)) (.m i)
  fetch (indexed 14 0) 16 1 (Single.lanes 0 (lane 0) (lane 1) (.c 0))

def crossSaved :=
  let op := fun o => E.op2 o (.reg (.v 0 0)) (.m 0)
  fetch (slot 32) 16 1 (Single.lanes 0 (op .clmulLo) (op .clmulHi) (.c 0))

def advance :=
  let v := E.add (.reg 13) (.c 1)
  [(13,v), (Loc.of, E.op (.ovfAdd 64) (.reg 13) (.c 1) (.c 0))] ++ X86.zs 64 v

def readState (s : State) (nx p : W) (size : Nat) (sets : List (Loc × E)) : State :=
  let ev := E.eval (fun _ => 0) nx s.reg (s.mem.word p size)
  ⟨setAll s.reg (sets.map (fun q => (q.1, ev q.2))), s.mem, nx⟩

section
variable {s : State} {u : Choices} {b : W} {I : Image} {bmi : Bool}
    {a n d : Nat} {es : List Event} {P : State → Prop}

theorem read {size align : Nat} {addr : E} {p : W} {sets : List (Loc × E)}
    (x : I.a64 = false) (inst : Scan.Decodes I a n (fetch addr size align sets))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (ptr : Single.eval s (b + BitVec.ofNat 64 (a+n)) addr = p) (ok : p.toNat % align = 0)
    (k : Scan.Runs bmi (readState s (b + BitVec.ofNat 64 (a+n)) p size sets)
      (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (⟨b + BitVec.ofNat 64 a, p, size, false, []⟩ :: es) P := by
  refine Single.next (Scan.atOffset bmi x inst hm pc ?_) k
  unfold Single.eval at ptr
  simp only [fetch, Micro.step, pc, ptr, ok, List.map_nil, List.append_nil]
  rfl

def loadBase := { fetch (slot 8) 8 1 [(1,.m 0)] with leaks := [.m 0] }

theorem base (x : I.a64 = false) (inst : Scan.Decodes I a n loadBase)
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi (readState s (b + BitVec.ofNat 64 (a+n)) (s.reg 4 + 8) 8 [(1,.m 0)])
      (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (⟨b + BitVec.ofNat 64 a, s.reg 4 + 8, 8, false,
      [s.mem.word (s.reg 4 + 8) 8 0]⟩ :: es) P := by
  refine Single.next (Scan.atOffset bmi x inst hm pc ?_) k
  simp only [loadBase, fetch, Micro.step, Nat.mod_one, pc]
  rfl

theorem scalar {sets : List (Loc × E)}
    (x : I.a64 = false) (inst : Scan.Decodes I a n (regs sets))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi (update s (b + BitVec.ofNat 64 (a+n)) (u 0) sets [])
      (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (quiet (b + BitVec.ofNat 64 a) :: es) P := by
  refine Single.next ?_ k
  rw [← pc]
  exact Scan.atOffset bmi x inst hm pc rfl

theorem aligned {sp off : W} (sp16 : sp.toNat % 16 = 0) (off16 : off.toNat % 16 = 0) :
    (sp + off).toNat % 16 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (show 16 ∣ 2^64 by decide), Nat.add_mod,
    sp16, off16]

theorem write {off : W} (x : I.a64 = false)
    (inst : Scan.Decodes I a n (spill off d))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (stack : Stack I b (s.reg 4)) (small : off.toNat ≤ 48) (ok : off.toNat % 16 = 0)
    (k : let mem := s.mem.write (s.reg 4 + off) 16 [s.reg (.v d 0), s.reg (.v d 1)]
         I.In b mem → Scan.Runs bmi ⟨s.reg, mem, b + BitVec.ofNat 64 (a+n)⟩
           (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (⟨b + BitVec.ofNat 64 a, s.reg 4 + off, 16, true, []⟩ :: es) P := by
  have mapped : I.In b (s.mem.write (s.reg 4 + off) 16 [s.reg (.v d 0), s.reg (.v d 1)]) := by
    obtain ⟨fit, _, room, sep⟩ := stack
    have h := Single.store_image hm fit (p := s.reg 4 + off)
      (by rw [BitVec.toNat_add]; omega)
      (by unfold Apart at *; rw [BitVec.toNat_add]; omega)
      (s.reg (.v d 1) ++ s.reg (.v d 0))
    simpa only [Single.storeElement, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_eq_right] using h
  refine Single.next (Scan.atOffset bmi x inst hm pc ?_) (k mapped)
  simp only [spill, slot, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval,
    Op.eval, pc, aligned stack.aligned ok]
  rfl

end

theorem highWord (m : Mem) (p : W) : m.word (p+8) 8 0 = m.word p 16 1 := by
  simp only [Mem.word, Nat.mul_zero, BitVec.add_zero]
  rfl

def cl (a b : W) := (Op.clmulLo.eval a b 0, Op.clmulHi.eval a b 0)

/-- Both schedules compute the same reduced result. The legacy SSE path
uses the opposite argument order in two XORs. -/
def value (avx : Bool) (a b c d e f r : W) : Element :=
  let l := cl a c
  let h := cl b d
  let k := cl e f
  let g := cl h.2 r
  let m0 := k.1 ^^^ l.1 ^^^ h.1 ^^^ g.1
  let m1 := k.2 ^^^ l.2 ^^^ h.2 ^^^ g.2
  if avx then
    let z := cl (h.1 ^^^ m1) r
    (z.2 ^^^ (m0 ^^^ l.2)) ++ (z.1 ^^^ (0#64 ^^^ l.1))
  else
    let z := cl (m1 ^^^ h.1) r
    (m0 ^^^ l.2 ^^^ z.2) ++ (0#64 ^^^ l.1 ^^^ z.1)

theorem value_eq (avx : Bool) (a b c d : W) :
    value avx a b c d (b ^^^ a) (d ^^^ c) 0x87 = mul (b ++ a) (d ++ c) := by
  cases avx <;> simp only [value, cl, Carryless.low, Carryless.high, BitVec.zero_xor,
    Bool.false_eq_true, ite_false, ite_true]
  · rw [← Reduction.formula]
    congr 1 <;> simp only [BitVec.xor_comm]
  · exact Reduction.formula a b c d

theorem value_swap (avx : Bool) (a b c d : W) :
    value avx a b c d (d ^^^ c) (b ^^^ a) 0x87 = mul (b ++ a) (d ++ c) := by
  have h (x y : W) : cl x y = cl y x := by
    simp only [cl, Carryless.low, Carryless.high, times_comm x y]
  rw [← value_eq avx, value, value, h (d ^^^ c) (b ^^^ a)]

end Callers.Hinoki.NovelBasis.Factor
