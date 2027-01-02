import Isa.X86.Decode.Fields
/-! # Rows of the decoder: moves, logic and shuffles under the names for doubles, and further forms of instructions in other tables -/
namespace Isa.X86.Dec
open Core

def legacyMixed : List HRow := [
  { is bs h := h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x18#8 && regF bs (h.k + 1) == 1#3 && !(h.rm bs (h.k + 1)).isReg,
    len bs h := (h.rm bs (h.k + 1)).fin,
    ins bs h := vI .prefetcht0 [.mem (h.rm bs (h.k + 1)).m] }]

/-- moves, broadcast, insertion -/
def vexDoubleMoves : List VRow := [
  { map := 1, pp := 1, op := 0x10, v := false,
    ins bs h := vI .vmovupd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl] },
  { map := 1, pp := 1, op := 0x11, reg := some false, v := false,
    ins bs h := vI .vmovupd [(h.rm bs).vop h.vl, .v (reg4 h.r (regF bs h.k)) h.vl] },
  { map := 1, pp := 3, op := 0x10, l := some false, reg := some false, v := false,
    ins bs h := vI .vmovsd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128] },
  { map := 1, pp := 1, op := 0x16, l := some false, reg := some false,
    ins bs h := vI .vmovhpd [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop 128] },
  { map := 1, pp := 0, op := 0x17, l := some false, reg := some false, v := false,
    ins bs h := vI .vmovhps [(h.rm bs).vop 128, .v (reg4 h.r (regF bs h.k)) h.vl] },
  { map := 2, pp := 1, op := 0x19, w := some false, l := some true, v := false,
    ins bs h := vI .vbroadcastsd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128] },
  { map := 3, pp := 1, op := 0x18, w := some false, l := some true, imm := 1,
    ins bs h := vI .vinsertf128 [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop 128, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] }]

/-- shuffles -/
def vexDoubleShuffles : List VRow := [
  { map := 1, pp := 1, op := 0xc6, imm := 1,
    ins bs h := vI .vshufpd [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x01, w := some true, l := some true, v := false, imm := 1,
    ins bs h := vI .vpermpd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x05, w := some false, v := false, imm := 1,
    ins bs h := vI .vpermilpd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x0f, imm := 1,
    ins bs h := vI .vpalignr [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] }]

/-- logic, a shift, a blend, a rotation of 32 bits -/
def vexOther : List VRow := [
  { map := 1, pp := 1, op := 0x57,
    ins bs h := vI .vxorpd (vexOps bs h) },
  { map := 2, pp := 1, op := 0x45, w := some false,
    ins bs h := vI .vpsrlvd (vexOps bs h) },
  { map := 3, pp := 1, op := 0x4a, w := some false, imm := 1,
    ins bs h := vI .vblendvps [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl, .v ((bs.getD (h.rm bs).fin 0#8).extractLsb' 4 4).toNat h.vl] },
  { map := 3, pp := 3, op := 0xf0, w := some false, l := some false, v := false, imm := 1,
    ins bs h := sI .rorx [.r (reg4 h.r (regF bs h.k)) 32, (h.rm bs).op 32, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] }]

def vexMixed : List VRow := vexDoubleMoves ++ vexDoubleShuffles ++ vexOther

def evexMixed : List ERow := [
  { map := 2, pp := 1, op := 0x34, w := some false, reg := some true, v := false, unit := fun h => 4 * 2 ^ h.ll,
    ins bs h := vI .vpmovzxwq [.v (h.reg bs) h.vl, h.op2 (h.rm bs (4 * 2 ^ h.ll)) 128] h.aaa (h.z == 1#1) },
  { map := 3, pp := 1, op := 0x03, w := some true, ll := [1, 2], reg := some false, bc := true, imm := 1, also := fun _ h => h.bc,
    ins bs h := vI .valignq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1) },
  { map := 3, pp := 1, op := 0x22, w := some true, ll := [0], reg := some true, mask := .none, unit := fun _ => 8, imm := 1, also := fun _ h => h.x == 0#1,
    ins bs h := vI .vpinsrq [.v (h.reg bs) h.vl, .v h.v h.vl, (h.rm bs 8).op0 64, .imm ((bs.getD (h.rm bs 8).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x3a, w := some true, ll := [2], reg := some false, unit := fun _ => 32, imm := 1,
    ins bs h := vI .vinserti64x4 [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs 32) 256, .imm ((bs.getD (h.rm bs 32).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1) }]

end Isa.X86.Dec
