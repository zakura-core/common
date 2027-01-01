import Isa.Instr
/-!
# From the fields of an AArch64 word to the instruction

Each definition in `Form` takes the fields of an encoding, under the names that the Sail specification of the architecture gives them, and says
whether the word is one that the model reads, which instruction it is, and the distance from the instruction to the address that it names.
-/
namespace Isa.A64.Decode

structure Reading where
  ok : Bool
  ins : Ins
  off : Option W

/-- The words with the bits value under mask -/
structure Row where
  mask : BitVec 32
  value : BitVec 32
  read : BitVec 32 → Reading

/-! ## Fields of several groups -/

/-- A field that names a register or, as 31, the stack pointer -/
def orSp (n : BitVec 5) : Nat := if n.toNat = 31 then 32 else n.toNat
def aDst (setf : Bool) (d : BitVec 5) : Nat := if setf then d.toNat else orSp d
def mode (wb post : Bool) (n : BitVec 5) (o : W) : Addr := if wb then (if post then .post (orSp n) o.toInt else .pre (orSp n) o.toInt) else .off (orSp n) o.toInt
def aCond (c : BitVec 4) : Cond := [.eq, .ne, .cs, .cc, .mi, .pl, .vs, .vc, .hi, .ls, .ge, .lt, .gt, .le, .al, .nv].getD c.toNat .al
def brCond (c : BitVec 4) : Cond := [Cond.eq, .ne, .cs, .cc, .mi, .pl, .vs, .vc, .hi, .ls, .ge, .lt, .gt, .le, .al, .nv].getD c.toNat .al
def shiftOf (x : BitVec 2) : Shift := if x = 0 then .lsl else if x = 1 then .lsr else if x = 2 then .asr else .ror
/-- Bits of an element and of a vector -/
def sizeBits (size : BitVec 2) : Nat := 8 * 2 ^ size.toNat
def vdSize (size : BitVec 2) : Nat := 8 * 2 ^ size.toNat
def qBits (Q : BitVec 1) : Nat := if Q = 1#1 then 128 else 64
def ld1Bits (Q : BitVec 1) : Nat := if Q == 1#1 then 128 else 64
/-- The size of the elements of a shift, by the highest bit of immh -/
def immhSize (immh : BitVec 4) : Nat := if immh.getLsbD 3 then 64 else if immh.getLsbD 2 then 32 else if immh.getLsbD 1 then 16 else 8
def regList (t : Nat) (k : Nat) : List Nat := (List.range k).map fun r => (t + r) % 32
def tblRegs (n r : Nat) : List Nat := (List.range r).map fun i => (n + i) % 32

/-! ## Fields of single groups -/

def aSel (inv inc : Bool) : CselOp := if inv then (if inc then .csneg else .csinv) else (if inc then .csinc else .csel)
def aImm (imm12 : BitVec 12) (sh : BitVec 1) : W := if sh = 0#1 then imm12.setWidth 64 else (imm12 ++ 0#12).setWidth 64
def bfOp (opc : BitVec 2) : Bfm := if opc = 0#2 then .sbfm else if opc = 1#2 then .bfm else .ubfm
def logicOf (opc : BitVec 2) : Logic := if opc = 1 then .orr else if opc = 2 then .eor else .and
def moveOf (opc : BitVec 2) : MovW := if opc = 0 then .movn else if opc = 2 then .movz else .movk
def extendOf (x : BitVec 3) : Extend := [.uxtb, .uxth, .uxtw, .uxtx, .sxtb, .sxth, .sxtw, .sxtx].getD x.toNat .sxtx
/-- The constant of a logical instruction: s + 1 ones, turned to the right by r in an element of e bits, repeated. -/
def maskSize (N : BitVec 1) (imms : BitVec 6) : Nat := 2 ^ (N ++ ~~~imms).toNat.log2
def maskOk (N : BitVec 1) (imms : BitVec 6) : Bool := 2 ≤ maskSize N imms && imms.toNat % maskSize N imms + 1 < maskSize N imms
def bitmask (N : BitVec 1) (imms immr : BitVec 6) (sf : BitVec 1) : W :=
  let e := maskSize N imms
  let ones := 2 ^ (imms.toNat % e + 1) - 1
  let r := immr.toNat % e
  let w := if sf = 1 then 64 else 32
  BitVec.ofNat 64 ((ones >>> r ||| ones <<< (e - r) % 2 ^ e) * ((2 ^ w - 1) / (2 ^ e - 1)))
def oneSf (opc size : BitVec 2) : Bool := if opc.getLsbD 1 then !opc.getLsbD 0 else size == 3#2
def oneOk (wb : Bool) (Rt Rn : BitVec 5) (opc size : BitVec 2) : Bool :=
  (!opc.getLsbD 1 || (size != 3#2 && (size != 2#2 || opc == 2#2))) && (!wb || Rn == 31#5 || Rn != Rt)
def oneIns (Rt : BitVec 5) (opc size : BitVec 2) (a : Addr) : Ins :=
  if opc == 0#2 then .st (2 ^ size.toNat) Rt.toNat a else .ld (2 ^ size.toNat) (opc.getLsbD 1) (oneSf opc size) Rt.toNat a
def mrExt (x : BitVec 3) : Extend := if x = 2#3 then .uxtw else if x = 3#3 then .uxtx else if x = 6#3 then .sxtw else .sxtx
def pairOk (wb : Bool) (Rt Rn Rt2 : BitVec 5) (L : BitVec 1) (opc : BitVec 2) : Bool :=
  opc != 3#2 && (L == 1#1 || opc != 1#2) && (L == 0#1 || Rt != Rt2) && (!wb || Rn == 31#5 || (Rt != Rn && Rt2 != Rn))
def pairIns (wb post : Bool) (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) : Ins :=
  let a := mode wb post Rn (imm7.signExtend 64 <<< (if opc == 2#2 then 3 else 2))
  if L == 0#1 then .stp (if opc == 2#2 then 8 else 4) Rt.toNat Rt2.toNat a
  else if opc == 1#2 then .ldpsw Rt.toNat Rt2.toNat a else .ldp (if opc == 2#2 then 8 else 4) Rt.toNat Rt2.toNat a
def vScale (opc size : BitVec 2) : Nat := if opc.getLsbD 1 then 4 + size.toNat else size.toNat
def vOneOk (opc size : BitVec 2) : Bool := 2 ≤ vScale opc size && vScale opc size ≤ 4 || opc == 1#2
def vOneIns (Rt : BitVec 5) (opc size : BitVec 2) (a : Addr) : Ins :=
  if opc.getLsbD 0 then .vldr (2 ^ vScale opc size) Rt.toNat a else .vstr (2 ^ vScale opc size) Rt.toNat a
def vregLog (opc size : BitVec 2) : Nat := if opc = 3#2 then 4 else size.toNat
def vPairIns (Rt Rt2 : BitVec 5) (L : BitVec 1) (opc : BitVec 2) (a : Addr) : Ins :=
  if L == 1#1 then .vldp (4 * 2 ^ opc.toNat) Rt.toNat Rt2.toNat a else .vstp (4 * 2 ^ opc.toNat) Rt.toNat Rt2.toNat a
def st1Ok (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (R L : BitVec 1) : Bool :=
  R == 0#1 && L == 0#1 && (opcode == 0#3 || (opcode == 2#3 && !size.getLsbD 0) || (opcode == 4#3 && (size == 0#2 || (size == 1#2 && S == 0#1))))
def st1Size (size : BitVec 2) (opcode : BitVec 3) : Nat := if opcode.getLsbD 2 then (if size == 1#2 then 64 else 32) else if opcode.getLsbD 1 then 16 else 8
def st1Index (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (Q : BitVec 1) : Nat := ((Q ++ S) ++ size).toNat / (st1Size size opcode / 8)
def ld1Regs (opcode : BitVec 4) : Nat := if opcode == 7#4 then 1 else if opcode == 10#4 then 2 else if opcode == 6#4 then 3 else 4
def ld1Ok (opcode : BitVec 4) (L : BitVec 1) : Bool := L == 1#1 && (opcode == 7#4 || opcode == 10#4 || opcode == 6#4 || opcode == 2#4)
def gmStOk (size : BitVec 2) (opcode : BitVec 4) (L : BitVec 1) : Bool := L == 0#1 && size == 3#2 && (opcode == 7#4 || opcode == 10#4 || opcode == 6#4 || opcode == 2#4)
def eltReg (Rm : BitVec 4) (M : BitVec 1) (size : BitVec 2) : BitVec 5 := if size = 1#2 then 0#1 ++ Rm else M ++ Rm
def eltIndex (H M L : BitVec 1) (size : BitVec 2) : Nat := if size = 1#2 then ((H ++ L) ++ M).toNat else (H ++ L).toNat
def rightOp (acc uns : Bool) : VShift := if acc then (if uns then .usra else .ssra) else (if uns then .ushr else .sshr)
def bitOf (x : BitVec 2) : V3 := if x = 0 then .eor else if x = 1 then .bsl else if x = 2 then .bit else .bif
/-- The 64 bits that movi, mvni, orr and bic make of eight bits -/
def expand (op : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8) : W :=
  let v := imm8.toNat
  let c := cmode.toNat
  BitVec.ofNat 64 <|
    if c < 8 then (v <<< (8 * (c / 2))) * 0x100000001
    else if c < 12 then (v <<< (8 * (c / 2 - 4))) * 0x1000100010001
    else if c = 12 then (v * 2 ^ 8 + 0xff) * 0x100000001
    else if c = 13 then (v * 2 ^ 16 + 0xffff) * 0x100000001
    else if op = 0 then v * 0x101010101010101
    else ((List.range 8).map fun i => v / 2 ^ i % 2 * 0xff * 2 ^ (8 * i)).sum
def immOf (op : BitVec 1) (cmode : BitVec 4) (q : Bool) (d : Nat) (p : W) : Ins :=
  if cmode.getLsbD 0 && cmode.toNat < 12 then .vimm (op == 0) q d p else if op = 1 ∧ cmode.toNat < 14 then .movi q d (~~~p) else .movi q d p
/-- the size of the elements, by the lowest bit of imm5 -/
def vdLog (imm5 : BitVec 5) : Nat := if imm5.getLsbD 0 then 0 else if imm5.getLsbD 1 then 1 else if imm5.getLsbD 2 then 2 else 3
def vdEl (imm5 : BitVec 5) : Nat := 8 * 2 ^ vdLog imm5
def vdIdx (imm5 : BitVec 5) : Nat := imm5.toNat >>> (vdLog imm5 + 1)
def vdUmovOk (imm5 : BitVec 5) (Q : BitVec 1) : Bool := imm5.extractLsb' 0 4 != 0#4 && ((vdLog imm5 == 3) == (Q == 1#1))

namespace Form

/-! ### Sums, logic, moves -/
def addImm (Rd Rn : BitVec 5) (imm12 : BitVec 12) (sh S op sf : BitVec 1) : Reading :=
  ⟨true,
   .addsub (op == 1#1) (S == 1#1) (sf == 1#1) (aDst (S == 1#1) Rd) (orSp Rn) (.imm (aImm imm12 sh)), none⟩
def addShift (Rd Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (sh : BitVec 2) (S op sf : BitVec 1) : Reading :=
  ⟨sh != 3#2 && (sf == 1#1 || imm6.extractLsb' 5 1 == 0#1),
   .addsub (op == 1#1) (S == 1#1) (sf == 1#1) Rd.toNat Rn.toNat (.reg Rm.toNat (shiftOf sh) imm6.toNat), none⟩
def addExt (Rd Rn : BitVec 5) (imm3 o : BitVec 3) (Rm : BitVec 5) (S op sf : BitVec 1) : Reading :=
  ⟨decide (imm3.toNat ≤ 4),
   .addsub (op == 1#1) (S == 1#1) (sf == 1#1) (aDst (S == 1#1) Rd) (orSp Rn) (.ext Rm.toNat (extendOf o) imm3.toNat), none⟩
def adcForm (Rd Rn Rm : BitVec 5) (S op sf : BitVec 1) : Reading :=
  ⟨true,
   .adcsbc (op == 1#1) (S == 1#1) (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat, none⟩
def logShift (Rd Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (N : BitVec 1) (sh opc : BitVec 2) (sf : BitVec 1) : Reading :=
  ⟨sf == 1#1 || imm6.extractLsb' 5 1 == 0#1,
   .logic (logicOf opc) (opc == 3#2) (N == 1#1) (sf == 1#1) Rd.toNat Rn.toNat (.reg Rm.toNat (shiftOf sh) imm6.toNat), none⟩
def logImm (Rd Rn : BitVec 5) (imms immr : BitVec 6) (N : BitVec 1) (opc : BitVec 2) (sf : BitVec 1) : Reading :=
  ⟨(sf == 1#1 || N == 0#1) && maskOk N imms,
   .logic (logicOf opc) (opc == 3#2) false (sf == 1#1) (aDst (opc == 3#2) Rd) Rn.toNat (.imm (bitmask N imms immr sf)), none⟩
def movW (Rd : BitVec 5) (imm : BitVec 16) (hw opc : BitVec 2) (sf : BitVec 1) : Reading :=
  ⟨opc != 1#2 && (sf == 1#1 || hw.extractLsb' 1 1 == 0#1),
   .movw (moveOf opc) (sf == 1#1) Rd.toNat imm.toNat hw.toNat, none⟩
def bitfield (Rd Rn : BitVec 5) (imms immr : BitVec 6) (N : BitVec 1) (opc : BitVec 2) (sf : BitVec 1) : Reading :=
  ⟨opc != 3#2 && N == sf && (sf == 1#1 || (immr.extractLsb' 5 1 == 0#1 && imms.extractLsb' 5 1 == 0#1)),
   .bitfield (bfOp opc) (sf == 1#1) Rd.toNat Rn.toNat immr.toNat imms.toNat, none⟩
def extr (Rd Rn : BitVec 5) (imms : BitVec 6) (Rm : BitVec 5) (N sf : BitVec 1) : Reading :=
  ⟨N == sf && (sf == 1#1 || imms.extractLsb' 5 1 == 0#1),
   .extr (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat imms.toNat, none⟩
def shiftv (Rd Rn : BitVec 5) (op2 : BitVec 2) (Rm : BitVec 5) (sf : BitVec 1) : Reading :=
  ⟨true,
   .shiftv (shiftOf op2) (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat, none⟩
def cselForm (Rd Rn : BitVec 5) (o2 : BitVec 1) (c : BitVec 4) (Rm : BitVec 5) (op sf : BitVec 1) : Reading :=
  ⟨true,
   .csel (aSel (op == 1#1) (o2 == 1#1)) (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat (aCond c), none⟩
def ccmpImm (f : BitVec 4) (Rn : BitVec 5) (c : BitVec 4) (imm5 : BitVec 5) (op sf : BitVec 1) : Reading :=
  ⟨true,
   .ccmp (!(op == 1#1)) (sf == 1#1) Rn.toNat (.imm (imm5.setWidth 64)) f.toNat (aCond c), none⟩
def ccmpReg (f : BitVec 4) (Rn : BitVec 5) (c : BitVec 4) (Rm : BitVec 5) (op sf : BitVec 1) : Reading :=
  ⟨true,
   .ccmp (!(op == 1#1)) (sf == 1#1) Rn.toNat (.reg Rm.toNat .lsl 0) f.toNat (aCond c), none⟩
def adr (d : BitVec 5) (hi : BitVec 19) (lo : BitVec 2) (op : BitVec 1) : Reading :=
  ⟨op == 0#1,
   .adr d.toNat, some ((hi ++ lo).signExtend 64)⟩
def adrp (d : BitVec 5) (hi : BitVec 19) (lo : BitVec 2) (op : BitVec 1) : Reading :=
  ⟨op == 1#1,
   .adrp d.toNat, some (((hi ++ lo) ++ 0#12).signExtend 64)⟩

/-! ### Products -/
def madd (Rd Rn Ra : BitVec 5) (o0 : BitVec 1) (Rm : BitVec 5) (sf : BitVec 1) : Reading :=
  ⟨true,
   .madd (o0 == 1#1) (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat Ra.toNat, none⟩
def maddl (Rd Rn Ra : BitVec 5) (o0 : BitVec 1) (Rm : BitVec 5) (U : BitVec 1) : Reading :=
  ⟨true,
   .maddl (U == 0#1) (o0 == 1#1) Rd.toNat Rn.toNat Rm.toNat Ra.toNat, none⟩
def mulh (Rd Rn Ra Rm : BitVec 5) (U : BitVec 1) : Reading :=
  ⟨true,
   .mulh (U == 0#1) Rd.toNat Rn.toNat Rm.toNat, none⟩

/-! ### Branches -/
def uncond (imm26 : BitVec 26) (op : BitVec 1) : Reading :=
  ⟨true,
   if op == 1#1 then .bl else .b, some ((imm26 ++ 0#2).signExtend 64)⟩
def ret (Rm Rn : BitVec 5) (M A : BitVec 1) (op : BitVec 2) (Z : BitVec 1) : Reading :=
  ⟨Rm == 0#5 && Rn == 30#5 && A == 0#1 && op == 2#2,
   .ret, none⟩
def br (Rm Rn : BitVec 5) (M A : BitVec 1) (op : BitVec 2) (Z : BitVec 1) : Reading :=
  ⟨Rm == 0#5 && A == 0#1 && (op == 0#2 || op == 1#2),
   .br (op == 1#2) Rn.toNat, none⟩
def cbz (Rt : BitVec 5) (imm19 : BitVec 19) (op sf : BitVec 1) : Reading :=
  ⟨true,
   .cbz (!(op == 0#1)) (sf == 1#1) Rt.toNat, some ((imm19 ++ 0#2).signExtend 64)⟩
def tbz (Rt : BitVec 5) (imm14 : BitVec 14) (b40 : BitVec 5) (op b5 : BitVec 1) : Reading :=
  ⟨true,
   .tbz (op == 1#1) Rt.toNat (b5 ++ b40).toNat, some ((imm14 ++ 0#2).signExtend 64)⟩
def bcond (cond : BitVec 4) (imm19 : BitVec 19) : Reading :=
  ⟨true,
   .bcond (brCond cond), some ((imm19 ++ 0#2).signExtend 64)⟩

/-! ### System -/
def hintNop (op2 : BitVec 3) (CRm : BitVec 4) : Reading :=
  ⟨op2 == 0#3 && CRm == 0#4,
   .nop, none⟩
def bti (op2 : BitVec 3) (CRm : BitVec 4) : Reading :=
  ⟨op2 == 2#3 && CRm == 4#4,
   .nop, none⟩
def paciasp : Reading := ⟨true, .nop, none⟩
def autiasp (op2 : BitVec 3) (CRm : BitVec 4) : Reading :=
  ⟨op2 == 5#3 && CRm == 3#4,
   .nop, none⟩
def dsb (opc : BitVec 2) (CRm : BitVec 4) : Reading :=
  ⟨CRm == 7#4,
   .barrier .dsb, none⟩
def isb (opc : BitVec 2) (CRm : BitVec 4) : Reading :=
  ⟨true,
   .barrier .isb, none⟩
def sb (opc : BitVec 2) (CRm : BitVec 4) : Reading :=
  ⟨true,
   .barrier .sb, none⟩
def msrImm (op2 : BitVec 3) (CRm : BitVec 4) (op1 : BitVec 3) : Reading :=
  ⟨op2 == 2#3 && op1 == 3#3,
   .msrImm .dit CRm.toNat, none⟩
def mrsDit (Rt : BitVec 5) (op2 : BitVec 3) (CRm CRn : BitVec 4) (op1 : BitVec 3) (o0 L : BitVec 1) : Reading :=
  ⟨op2 == 5#3 && CRm == 2#4 && CRn == 4#4 && op1 == 3#3 && o0 == 1#1 && L == 1#1,
   .mrs Rt.toNat .dit, none⟩
def msrDit (Rt : BitVec 5) (op2 : BitVec 3) (CRm CRn : BitVec 4) (op1 : BitVec 3) (o0 L : BitVec 1) : Reading :=
  ⟨op2 == 5#3 && CRm == 2#4 && CRn == 4#4 && op1 == 3#3 && o0 == 1#1 && L == 0#1,
   .msr .dit Rt.toNat, none⟩

/-! ### Loads and stores of general registers -/
def oneOff (Rt Rn : BitVec 5) (imm : BitVec 12) (opc size : BitVec 2) : Reading :=
  ⟨oneOk false Rt Rn opc size,
   oneIns Rt opc size (mode false false Rn (imm.setWidth 64 <<< size.toNat)), none⟩
def onePre (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) : Reading :=
  ⟨oneOk true Rt Rn opc size,
   oneIns Rt opc size (mode true false Rn (imm.signExtend 64)), none⟩
def onePost (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) : Reading :=
  ⟨oneOk true Rt Rn opc size,
   oneIns Rt opc size (mode true true Rn (imm.signExtend 64)), none⟩
def oneUns (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) : Reading :=
  ⟨oneOk false Rt Rn opc size,
   oneIns Rt opc size (mode false false Rn (imm.signExtend 64)), none⟩
def oneReg (Rt Rn : BitVec 5) (S : BitVec 1) (x : BitVec 3) (Rm : BitVec 5) (opc size : BitVec 2) : Reading :=
  ⟨x.getLsbD 1 && oneOk false Rt Rn opc size,
   oneIns Rt opc size (.idx (orSp Rn) Rm.toNat (mrExt x) (if S = 1#1 then size.toNat else 0)), none⟩
def pairOff (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) : Reading :=
  ⟨pairOk false Rt Rn Rt2 L opc,
   pairIns false false Rt Rn Rt2 imm7 L opc, none⟩
def pairPre (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) : Reading :=
  ⟨pairOk true Rt Rn Rt2 L opc,
   pairIns true false Rt Rn Rt2 imm7 L opc, none⟩
def pairPost (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) : Reading :=
  ⟨pairOk true Rt Rn Rt2 L opc,
   pairIns true true Rt Rn Rt2 imm7 L opc, none⟩

/-! ### Loads and stores of vector registers -/
def vOneOff (Rt Rn : BitVec 5) (imm : BitVec 12) (opc size : BitVec 2) : Reading :=
  ⟨vOneOk opc size,
   vOneIns Rt opc size (mode false false Rn (imm.setWidth 64 <<< vScale opc size)), none⟩
def vOnePre (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) : Reading :=
  ⟨vOneOk opc size,
   vOneIns Rt opc size (mode true false Rn (imm.signExtend 64)), none⟩
def vOnePost (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) : Reading :=
  ⟨vOneOk opc size,
   vOneIns Rt opc size (mode true true Rn (imm.signExtend 64)), none⟩
def vOneUns (Rt Rn : BitVec 5) (imm : BitVec 9) (opc size : BitVec 2) : Reading :=
  ⟨vOneOk opc size,
   vOneIns Rt opc size (mode false false Rn (imm.signExtend 64)), none⟩
def vldReg (Rt Rn : BitVec 5) (S : BitVec 1) (x : BitVec 3) (Rm : BitVec 5) (opc size : BitVec 2) : Reading :=
  ⟨x.getLsbD 1 && (opc == 3#2 && size == 0#2 || opc == 1#2),
   .vldr (2 ^ vregLog opc size) Rt.toNat (.idx (orSp Rn) Rm.toNat (mrExt x) (if S = 1#1 then vregLog opc size else 0)), none⟩
def vPairOff (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) : Reading :=
  ⟨(opc == 1#2 || opc == 2#2) && (L == 0#1 || Rt != Rt2),
   vPairIns Rt Rt2 L opc (mode false false Rn (imm7.signExtend 64 <<< (2 + opc.toNat))), none⟩
def vPairPre (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) : Reading :=
  ⟨(opc == 1#2 || opc == 2#2) && (L == 0#1 || Rt != Rt2),
   vPairIns Rt Rt2 L opc (mode true false Rn (imm7.signExtend 64 <<< (2 + opc.toNat))), none⟩
def vPairPost (Rt Rn Rt2 : BitVec 5) (imm7 : BitVec 7) (L : BitVec 1) (opc : BitVec 2) : Reading :=
  ⟨(opc == 1#2 || opc == 2#2) && (L == 0#1 || Rt != Rt2),
   vPairIns Rt Rt2 L opc (mode true true Rn (imm7.signExtend 64 <<< (2 + opc.toNat))), none⟩
def ld1Off (Rt Rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4) (L Q : BitVec 1) : Reading :=
  ⟨ld1Ok opcode L,
   .ld1 ⟨8 * 2 ^ size.toNat, ld1Bits Q / (8 * 2 ^ size.toNat)⟩ (regList Rt.toNat (ld1Regs opcode)) (mode false false Rn 0), none⟩
def ld1Post (Rt Rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4) (Rm : BitVec 5) (L Q : BitVec 1) : Reading :=
  ⟨Rm == 31#5 && ld1Ok opcode L,
   .ld1 ⟨8 * 2 ^ size.toNat, ld1Bits Q / (8 * 2 ^ size.toNat)⟩ (regList Rt.toNat (ld1Regs opcode)) (mode true true Rn (BitVec.ofNat 64 (ld1Regs opcode * ld1Bits Q / 8))), none⟩
def gmStOff (Rt Rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4) (L Q : BitVec 1) : Reading :=
  ⟨gmStOk size opcode L,
   .st1 ⟨64, ld1Bits Q / 64⟩ (regList Rt.toNat (ld1Regs opcode)) (mode false false Rn 0), none⟩
def gmStPost (Rt Rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4) (Rm : BitVec 5) (L Q : BitVec 1) : Reading :=
  ⟨Rm == 31#5 && gmStOk size opcode L,
   .st1 ⟨64, ld1Bits Q / 64⟩ (regList Rt.toNat (ld1Regs opcode)) (mode true true Rn (BitVec.ofNat 64 (ld1Regs opcode * ld1Bits Q / 8))), none⟩
def gmElOff (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (o2 : BitVec 1) (R L Q : BitVec 1) : Reading :=
  ⟨R == 0#1 && L == 1#1 && st1Ok size S opcode 0#1 0#1,
   .ld1El (st1Size size opcode) Rt.toNat (st1Index size S opcode Q) (mode false false Rn 0), none⟩
def gmElPost (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (Rm : BitVec 5) (R L Q : BitVec 1) : Reading :=
  ⟨Rm == 31#5 && (R == 0#1 && L == 1#1 && st1Ok size S opcode 0#1 0#1),
   .ld1El (st1Size size opcode) Rt.toNat (st1Index size S opcode Q) (mode true true Rn (BitVec.ofNat 64 (st1Size size opcode / 8))), none⟩
def st1Off (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (o2 : BitVec 1) (R L Q : BitVec 1) : Reading :=
  ⟨st1Ok size S opcode R L,
   .st1El (st1Size size opcode) Rt.toNat (st1Index size S opcode Q) (mode false false Rn 0), none⟩
def st1Post (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (Rm : BitVec 5) (R L Q : BitVec 1) : Reading :=
  ⟨Rm == 31#5 && st1Ok size S opcode R L,
   .st1El (st1Size size opcode) Rt.toNat (st1Index size S opcode Q) (mode true true Rn (BitVec.ofNat 64 (st1Size size opcode / 8))), none⟩
def gmRepOff (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (o2 : BitVec 1) (R L Q : BitVec 1) : Reading :=
  ⟨R == 0#1 && L == 1#1 && opcode == 6#3 && S == 0#1,
   .ld1r ⟨8 * 2 ^ size.toNat, ld1Bits Q / (8 * 2 ^ size.toNat)⟩ Rt.toNat (mode false false Rn 0), none⟩
def gmRepPost (Rt Rn : BitVec 5) (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (Rm : BitVec 5) (R L Q : BitVec 1) : Reading :=
  ⟨Rm == 31#5 && (R == 0#1 && L == 1#1 && opcode == 6#3 && S == 0#1),
   .ld1r ⟨8 * 2 ^ size.toNat, ld1Bits Q / (8 * 2 ^ size.toNat)⟩ Rt.toNat (mode true true Rn (BitVec.ofNat 64 (8 * 2 ^ size.toNat / 8))), none⟩

/-! ### Vectors: arithmetic and logic -/
def vAdd (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2 || Q == 1#1,
   .v3 (if U == 1#1 then .sub else .add) ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def addScalar (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U : BitVec 1) : Reading :=
  ⟨size == 3#2,
   .v3 (if U == 1#1 then .sub else .add) ⟨64, 1⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def vTst (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2 || Q == 1#1,
   .v3 (if U == 0#1 then .cmtst else .cmeq) ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def vNeg (Rd Rn : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨U == 1#1 && (size != 3#2 || Q == 1#1),
   .vunary .neg false ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat, none⟩
def vAnd (Rd Rn Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨true,
   .v3 (if size.getLsbD 1 then (if size.getLsbD 0 then .orn else .orr) else (if size.getLsbD 0 then .bic else .and)) ⟨8, qBits Q / 8⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def vEor (Rd Rn Rm : BitVec 5) (opc2 : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨true,
   .v3 (bitOf opc2) ⟨8, qBits Q / 8⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def vImm (Rd : BitVec 5) (h g f e d : BitVec 1) (cmode : BitVec 4) (c b a op Q : BitVec 1) : Reading :=
  ⟨cmode != 15#4,
   immOf op cmode (Q == 1#1) Rd.toNat (expand op cmode (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h)), none⟩
def mulEl (Rd Rn : BitVec 5) (H : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨size == 1#2 || size == 2#2,
   .v3el .mul ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size), none⟩
def mlaEl (Rd Rn : BitVec 5) (H : BitVec 1) (o2 : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨size == 1#2 || size == 2#2,
   .v3el (if o2 == 1#1 then .mls else .mla) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size), none⟩
def mullV (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2,
   .vlong (if U == 1#1 then .umull else .smull) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def mlalV (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size != 3#2,
   .vlong (if o1 == 1#1 then (if U == 1#1 then .umlsl else .smlsl) else (if U == 1#1 then .umlal else .smlal)) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def mullEl (Rd Rn : BitVec 5) (H : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size == 1#2 || size == 2#2,
   .vlongEl (if U == 1#1 then .umull else .smull) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size), none⟩
def mlalEl (Rd Rn : BitVec 5) (H : BitVec 1) (o2 : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨size == 1#2 || size == 2#2,
   .vlongEl (if o2 == 1#1 then (if U == 1#1 then .umlsl else .smlsl) else (if U == 1#1 then .umlal else .smlal)) (Q == 1#1) ⟨2 * sizeBits size, 64 / sizeBits size⟩ Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size), none⟩

/-! ### Vectors: shifts -/
def vShl (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) (Q : BitVec 1) : Reading :=
  ⟨immh != 0#4 && (Q == 1#1 || !immh.getLsbD 3),
   .vshift .shl false ⟨immhSize immh, qBits Q / immhSize immh⟩ Rd.toNat Rn.toNat ((immh ++ immb).toNat - immhSize immh), none⟩
def vUshl (Rd Rn : BitVec 5) (S R : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨S == 0#1 && R == 0#1 && (size != 3#2 || Q == 1#1),
   .v3 (if U == 1#1 then .ushl else .sshl) ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def right (Rd Rn : BitVec 5) (o0 o1 : BitVec 1) (immb : BitVec 3) (immh : BitVec 4) (U Q : BitVec 1) : Reading :=
  ⟨o1 == 0#1 && immh != 0#4 && (Q == 1#1 || !immh.getLsbD 3),
   .vshift (rightOp (o0 == 1#1) (U == 1#1)) false ⟨immhSize immh, qBits Q / immhSize immh⟩ Rd.toNat Rn.toNat (2 * immhSize immh - (immh ++ immb).toNat), none⟩
def shrnV (Rd Rn : BitVec 5) (op : BitVec 1) (immb : BitVec 3) (immh : BitVec 4) (Q : BitVec 1) : Reading :=
  ⟨immh != 0#4 && !immh.getLsbD 3,
   .vshift (if op == 1#1 then .rshrn else .shrn) (Q == 1#1) ⟨immhSize immh, (if Q == 1#1 then 128 else 64) / immhSize immh⟩ Rd.toNat Rn.toNat (2 * immhSize immh - (immh ++ immb).toNat - 1 + 1), none⟩
def shllV (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) (U Q : BitVec 1) : Reading :=
  ⟨immh != 0#4 && !immh.getLsbD 3,
   .vshift (if U == 1#1 then .ushll else .sshll) (Q == 1#1) ⟨2 * immhSize immh, 64 / immhSize immh⟩ Rd.toNat Rn.toNat ((immh ++ immb).toNat - immhSize immh), none⟩

/-! ### Vectors: moves and permutations -/
def vDup (Rd Rn imm5 : BitVec 5) (Q : BitVec 1) : Reading :=
  ⟨imm5.extractLsb' 0 4 != 0#4 && (vdLog imm5 != 3 || Q == 1#1),
   .dupGen ⟨vdEl imm5, qBits Q / vdEl imm5⟩ Rd.toNat Rn.toNat, none⟩
def vIns (Rd Rn imm5 : BitVec 5) : Reading :=
  ⟨imm5.extractLsb' 0 4 != 0#4,
   .insGen (vdEl imm5) Rd.toNat (vdIdx imm5) Rn.toNat, none⟩
def vUmov (Rd Rn imm5 : BitVec 5) (Q : BitVec 1) : Reading :=
  ⟨vdUmovOk imm5 Q,
   .umov (vdEl imm5) Rd.toNat Rn.toNat (vdIdx imm5), none⟩
def insEl (Rd Rn : BitVec 5) (imm4 : BitVec 4) (imm5 : BitVec 5) : Reading :=
  ⟨imm5.extractLsb' 0 4 != 0#4,
   .insEl (vdEl imm5) Rd.toNat (vdIdx imm5) Rn.toNat (imm4.toNat >>> vdLog imm5), none⟩
def fmovGen (Rd Rn : BitVec 5) (opcode : BitVec 3) (rmode ftype : BitVec 2) (sf : BitVec 1) : Reading :=
  ⟨sf == 1#1 && ftype == 1#2 && rmode == 0#2 && (opcode == 6#3 || opcode == 7#3),
   .fmovGen (opcode == 7#3) Rd.toNat Rn.toNat, none⟩
def vRev (Rd Rn : BitVec 5) (o0 : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) : Reading :=
  ⟨o0 == 0#1 && U == 0#1 && size != 3#2,
   .vunary .rev64 false ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat, none⟩
def xtnV (Rd Rn : BitVec 5) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨size != 3#2,
   .vunary .xtn (Q == 1#1) ⟨sizeBits size, (if Q == 1#1 then 128 else 64) / sizeBits size⟩ Rd.toNat Rn.toNat, none⟩
def ext (Rd Rn : BitVec 5) (imm4 : BitVec 4) (Rm : BitVec 5) (Q : BitVec 1) : Reading :=
  ⟨Q == 1#1 || imm4.extractLsb' 3 1 == 0#1,
   .vext (Q == 1#1) Rd.toNat Rn.toNat Rm.toNat imm4.toNat, none⟩
def zip (Rd Rn : BitVec 5) (op : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨size ++ Q != 6#3,
   .v3 (if op == 1#1 then .zip2 else .zip1) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def uzp (Rd Rn : BitVec 5) (op : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨size ++ Q != 6#3,
   .v3 (if op == 1#1 then .uzp2 else .uzp1) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def trn (Rd Rn : BitVec 5) (op : BitVec 1) (Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) : Reading :=
  ⟨size ++ Q != 6#3,
   .v3 (if op == 1#1 then .trn2 else .trn1) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat, none⟩
def tbl (Rd Rn : BitVec 5) (op : BitVec 1) (len : BitVec 2) (Rm : BitVec 5) (Q : BitVec 1) : Reading :=
  ⟨true,
   .tbl (op == 1#1) (Q == 1#1) Rd.toNat (tblRegs Rn.toNat (len.toNat + 1)) Rm.toNat, none⟩

/-! ### SVE, for any vector length -/
def zMul (size : BitVec 2) (Zm Zn Zd : BitVec 5) : Reading :=
  ⟨size == 3#2,
   .z3 anyVl .mul 64 Zd.toNat Zn.toNat Zm.toNat, none⟩
def zMla (size : BitVec 2) (Zm : BitVec 5) (op : BitVec 1) (Pg : BitVec 3) (Zn Zda : BitVec 5) : Reading :=
  ⟨size == 3#2,
   .zp anyVl .mla 64 Zda.toNat Pg.toNat Zn.toNat Zm.toNat, none⟩
def zAdr (sz : BitVec 1) (Zm : BitVec 5) (msz : BitVec 2) (Zn Zd : BitVec 5) : Reading :=
  ⟨sz == 1#1,
   .zadr anyVl 64 Zd.toNat Zn.toNat Zm.toNat msz.toNat, none⟩
def ptrue (size : BitVec 2) (S : BitVec 1) (pat : BitVec 5) (Pd : BitVec 4) : Reading :=
  ⟨size == 3#2 && (pat == 1#5 || pat == 2#5),
   .ptrue anyVl Pd.toNat 64 pat.toNat, none⟩
def zMulh (size : BitVec 2) (Zm : BitVec 5) (R : BitVec 1) (Zn Zd : BitVec 5) : Reading :=
  ⟨size == 3#2,
   .z3 anyVl .sqrdmulh 64 Zd.toNat Zn.toNat Zm.toNat, none⟩
def zMlah (size : BitVec 2) (Zm : BitVec 5) (S : BitVec 1) (Zn Zda : BitVec 5) : Reading :=
  ⟨size == 3#2,
   .z3 anyVl .sqrdmlah 64 Zda.toNat Zn.toNat Zm.toNat, none⟩

end Form
end Isa.A64.Decode
