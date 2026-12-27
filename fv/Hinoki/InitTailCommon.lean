import Hinoki.Row
import Hinoki.TargetBit
import Machine.ScanStep

/-! The two builds interleave different vector instructions with the
same scalar procedure. Track the actual bit mask, the result of SETNE
and both memory accesses, including preservation of the last store's
instruction bytes by the first store. -/
namespace Hinoki.InitTailCommon
open Isa Isa.Core Machine

def zero32 (r : Loc) :=
  let a := (E.reg r).ext 0 32
  let v := E.xor a a
  regs ((r, v.ext 0 32) :: X86.logicFlags 32 v)

def doubleShift :=
  let n := (E.reg 1).ext 0 6
  let v := E.or (.op2 .shl (.reg 10) n) (.op2 .shr (.reg 8) (.sub (.c 64) n))
  regs [(10,v)] [.cf,.zf,.sf,.of]

def shift (r : Loc) :=
  regs [(r, .op2 .shl (.reg r) ((E.reg 1).ext 0 6))] [.cf,.zf,.sf,.of]

def test := regs (X86.logicFlags 8 (.and ((E.reg 1).ext 0 8) (.c 64)))

def move (d r : Loc) :=
  regs [(d, E.mux (.op1 .eqz (.reg .zf)) (.reg r) (.reg d))]

def logic (d : Loc) (v : E) := regs ((d,v) :: X86.logicFlags 64 v)

def setNE (d : Loc) := regs [X86.setReg d 8 (.op1 .eqz (.reg .zf))]

def scale (d : Loc) :=
  let v := (E.reg d).shl 57
  regs ([(d,v), (.cf,(E.reg d).ext 7 1)] ++ X86.zs 64 v) [.of]

def xorLoad (r : Loc) (d : W) : Micro :=
  let v := E.xor (.reg r) (.m 0)
  { acc := some { addr := .add (.reg 9) (.add (.reg 15) (.c d)), size := 8, load := true }
    sets := (r,v) :: X86.logicFlags 64 v }

def store (r : Loc) (d : W) : Micro :=
  { acc := some { addr := .add (.reg 9) (.add (.reg 4) (.c d)), size := 8, store := [.reg r] } }

def read (pc p : W) : Event := ⟨pc,p,8,false,[]⟩

def advance (s : State) (nx : W) (u : Loc → W) (μ : Micro) (ld : Nat → W := fun _ => 0) : State :=
  let ev := E.eval (fun _ => 0) nx s.reg ld
  ⟨setAll s.reg (μ.sets.map (fun p => (p.1, ev p.2)) ++ μ.undef.map (fun l => (l,u l))), s.mem, nx⟩

variable {I : Image} {bmi1 : Bool} {base p d : W} {a n r : Nat} {s t : State} {u : Choices}
  {es : List Event} {P : State → Prop}

private theorem cons {e : Event}
    (h : Scan.step bmi1 (u 0) s = some (t,[e]))
    (k : Scan.Runs bmi1 t (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (e :: es) P := by
  obtain ⟨v,hv,hp⟩ := k
  exact ⟨v,Scan.cons (u := u) (n := es.length) h hv,hp⟩

theorem reg {μ : Micro}
    (x : I.a64 = false) (ins : Scan.Decodes I a n μ)
    (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (plain : μ = regs μ.sets μ.undef)
    (k : Scan.Runs bmi1 (advance s (base + BitVec.ofNat 64 (a+n)) (u 0) μ)
      (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (quiet (base + BitVec.ofNat 64 a) :: es) P := by
  refine cons (Scan.atOffset bmi1 x ins hm pc ?_) k
  rw [plain, ← pc]
  rfl

theorem load
    (x : I.a64 = false) (ins : Scan.Decodes I a n (xorLoad r d))
    (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (ptr : s.reg 9 + (s.reg 15 + d) = p)
    (k : Scan.Runs bmi1 (advance s (base + BitVec.ofNat 64 (a+n)) (u 0)
      (xorLoad r d) (s.mem.word p 8)) (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (read (base + BitVec.ofNat 64 a) p :: es) P := by
  refine cons (Scan.atOffset bmi1 x ins hm pc ?_) k
  simp only [xorLoad, Micro.step, Nat.mod_one, E.add, E.op2, E.reg, E.c, E.eval,
    Src.eval, Op.eval, pc, ptr]
  rfl

theorem write
    (x : I.a64 = false) (ins : Scan.Decodes I a n (store r d))
    (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (ptr : s.reg 9 + (s.reg 4 + d) = p)
    (k : Scan.Runs bmi1 ⟨s.reg, s.mem.write p 8 [s.reg r], base + BitVec.ofNat 64 (a+n)⟩
      (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (writeEvent (base + BitVec.ofNat 64 a) p :: es) P := by
  refine cons (Scan.atOffset bmi1 x ins hm pc ?_) k
  simp only [store, Micro.step, Nat.mod_one, E.add, E.op2, E.reg, E.c, E.eval,
    Src.eval, Op.eval, pc, ptr]
  rfl

theorem mapped {m : Mem} {sp : W}
    (hm : I.In base m) (fits : base.toNat + I.bytes.length ≤ 2^64)
    (bound : sp.toNat + 2048 ≤ 2^64) (sep : Apart base I.bytes.length sp 2048)
    (i : Fin 128) (v : W) : I.In base (m.write (address sp i) 8 [v]) := by
  have ap := address_nat bound i
  have ok : Link.Misses I base (writeEvent 0 (address sp i)) :=
    Link.misses_of (al := fun _ => True) ⟨fits,trivial⟩ (.inr (.inr ⟨sp,2048,sep,
      by change _ ≤ (address sp i).toNat; omega,
      by change (address sp i).toNat + 8 ≤ _; omega,bound⟩))
  intro k b hk
  exact (ite_eq_right (ok rfl k (List.getElem?_eq_some_iff.mp hk).1)).trans (hm k b hk)

theorem swap (m : Mem) (p lo hi : W) (bound : p.toNat + 16 ≤ 2^64) :
    (m.write p 8 [lo]).write (p+8) 8 [hi] = put m p lo hi := by
  have ha : (p + 8).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add]; change (p.toNat + 8) % _ = _; omega
  funext x
  unfold put Mem.write
  split <;> split <;> try rfl
  rename_i a b
  rw [BitVec.toNat_sub] at a b
  omega

/-- Actual count truncations and flags of SHLD, SHL, TEST and CMOVNE. -/
def clear (a : W) := W.ext (W.ext a 0 32 ^^^ W.ext a 0 32) 0 32

def machineMasks (old one count ax : W) :=
  let n := W.ext count 0 6
  let a := Op.shl.eval old n 0 ||| Op.shr.eval one (64 - n) 0
  let b := Op.shl.eval 1 n 0
  let testBit := W.ext (W.ext count 0 8 &&& 64) 0 8
  let ne := Op.eqz.eval (Op.eqz.eval testBit 0 0) 0 0
  (Op.mux.eval ne b a, Op.mux.eval ne ax b)

theorem masks (a : W) (i : Fin 128) :
    machineMasks (clear a) 1 (BitVec.ofNat 64 i.val) 0 = TargetBit.masks i := by
  have check : ∀ j : Fin 128,
      machineMasks 0 1 (BitVec.ofNat 64 j.val) 0 = TargetBit.masks j := by decide +kernel
  rw [clear, BitVec.xor_self]
  exact check i

def combine (a hi lo : W) (m : W × W) :=
  let v := (m.2 &&& lo) ||| (m.1 &&& hi)
  let byte := W.ext (Op.eqz.eval (Op.eqz.eval v 0 0) 0 0) 0 8
  (((clear a >>> 8) <<< 8) ||| byte) <<< 57

private theorem setByte (v : W) :
    W.ext (Op.eqz.eval (Op.eqz.eval v 0 0) 0 0) 0 8 = if v = 0#64 then 0 else 1 := by
  simp only [Op.eval, W.ofBool, decide_eq_true_eq]
  by_cases h : v = 0
  · rw [h]; rfl
  rw [ite_eq_right h, ite_eq_right (show v ≠ 0#64 from h)]
  rfl

theorem selected (a hi lo : W) (i : Fin 128) :
    combine a hi lo (TargetBit.masks i) ++ 0#64 = TargetBit.select hi lo i := by
  unfold combine TargetBit.select clear
  rw [BitVec.xor_self, BitVec.and_comm _ lo, BitVec.and_comm _ hi, BitVec.or_comm (lo &&& _)]
  dsimp only
  rw [setByte, show (W.ext 0#64 0 32 >>> 8) <<< 8 = 0#64 by rfl, BitVec.zero_or]

def bit (d : Loc) (s : State) :=
  combine (s.reg d) (s.reg 7) (s.reg 6)
    (machineMasks (clear (s.reg 10)) (s.reg 8) (s.reg 1) (s.reg 0))

def low (s : State) (i : Fin 128) (lo : W) := lo ^^^ s.mem.word (address (s.reg 15) i) 8 0
def high (d : Loc) (s : State) (i : Fin 128) (hi : W) := bit d s ^^^ hi ^^^ s.mem.word (address (s.reg 15) i + 8) 8 0

theorem stored (d : Loc) (s : State) (i : Fin 128) (lo hi sp : W)
    (ax : s.reg 0 = 0) (one : s.reg 8 = 1) (idx : s.reg 1 = BitVec.ofNat 64 i.val)
    (bound : sp.toNat + 2048 ≤ 2^64) :
    let p := address sp i
    let m := (s.mem.write p 8 [low s i lo]).write (p+8) 8 [high d s i hi]
    weight m sp i = (hi ++ lo) ^^^ TargetBit.select (s.reg 7) (s.reg 6) i ^^^ weight s.mem (s.reg 15) i := by
  dsimp only [weight]
  have small : (address sp i).toNat + 16 ≤ 2^64 := by rw [address_nat bound]; omega
  rw [swap _ _ _ _ small, put_read]
  have sel : bit d s ++ 0#64 = TargetBit.select (s.reg 7) (s.reg 6) i := by
    rw [bit, ax, one, idx, masks, selected]
  have h (m : Mem) (p : W) : m.word (p+8) 8 0 = m.word p 16 1 := by
    unfold Mem.word
    rw [show BitVec.ofNat 64 (8*0) = 0#64 by rfl, BitVec.add_zero]; rfl
  rw [← sel, BitVec.xor_append, BitVec.xor_append, low, high, h, BitVec.xor_comm (bit d s) hi,
    BitVec.xor_zero]
  rfl

theorem frame (m : Mem) (sp : W) (i : Fin 128) (bound : sp.toNat + 2048 ≤ 2^64)
    (lo hi : W) (x : W) (hx : ¬ Within x (address sp i) 16) :
    let p := address sp i
    ((m.write p 8 [lo]).write (p+8) 8 [hi]) x = m x := by
  have small : (address sp i).toNat + 16 ≤ 2^64 := by rw [address_nat bound]; omega
  dsimp only
  rw [swap _ _ _ _ small, put_frame _ _ _ _ _ hx small]

private theorem untouched (r : Loc) (reg : Loc → W) (ws : List (Loc × W))
    (h : ∀ w ∈ ws, w.1 ≠ r) : setAll reg ws r = reg r := by
  induction ws generalizing reg with
  | nil => rfl
  | cons w ws ih =>
    rw [setAll, ih _ (fun _ hw => h _ (List.mem_cons_of_mem _ hw)),
      ite_eq_right (Ne.symm (h w (by simp)))]

theorem kept {s : State} {nx : W} {u : Loc → W} {μ : Micro} {ld : Nat → W}
    {r : Loc} {changed : List Loc} (hr : r ∉ changed) (small : r < Loc.v 3 0)
    (ok : ∀ l ∈ μ.sets.map Prod.fst ++ μ.undef, l ∈ changed ∨ Loc.v 3 0 ≤ l) :
    (advance s nx u μ ld).reg r = s.reg r := by
  apply untouched
  intro w hw e
  have mem : w.1 ∈ μ.sets.map Prod.fst ++ μ.undef := by
    rcases List.mem_append.mp hw with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_right _ hz
  rw [e] at mem
  exact (ok _ mem).elim hr (Nat.not_le.mpr small)

end Hinoki.InitTailCommon
