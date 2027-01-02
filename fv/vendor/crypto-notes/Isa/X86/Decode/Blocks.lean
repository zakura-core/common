import Isa.X86.Decode.Fields
/-! # Rows of the decoder: moves, broadcasts, insertion, extraction, widening -/
namespace Isa.X86.Dec
open Core

/-- aligned moves, duplication -/
def vexCopies : List VRow := [
  { map := 1, pp := 0, op := 0x16, l := some false, reg := some false,
    ins bs h := vI .vmovhps [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop 128] },
  { map := 1, pp := 1, op := 0x6f, reg := some false, v := false,
    ins bs h := vI .vmovdqa [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl] },
  { map := 1, pp := 1, op := 0x7f, reg := some false, v := false,
    ins bs h := vI .vmovdqa [(h.rm bs).vop h.vl, .v (reg4 h.r (regF bs h.k)) h.vl] },
  { map := 1, pp := 2, op := 0x12, v := false,
    ins bs h := vI .vmovsldup [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl] },
  { map := 1, pp := 3, op := 0x12, v := false,
    ins bs h := vI .vmovddup [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl] }]

/-- widening, broadcast -/
def vexWiden : List VRow := [
  { map := 2, pp := 1, op := 0x21, reg := some false, v := false,
    ins bs h := vI .vpmovsxbd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128] },
  { map := 2, pp := 1, op := 0x22, reg := some false, v := false,
    ins bs h := vI .vpmovsxbq [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128] },
  { map := 2, pp := 1, op := 0x30, v := false,
    ins bs h := vI .vpmovzxbw [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128] },
  { map := 2, pp := 1, op := 0x32, reg := some false, v := false,
    ins bs h := vI .vpmovzxbq [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128] },
  { map := 2, pp := 1, op := 0x33, reg := some false, v := false,
    ins bs h := vI .vpmovzxwd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128] },
  { map := 2, pp := 1, op := 0x78, w := some false, l := some true, v := false,
    ins bs h := vI .vpbroadcastb [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128] }]

/-- insertion and extraction -/
def vexParts : List VRow := [
  { map := 3, pp := 1, op := 0x16, w := some false, l := some false, reg := some false, v := false, imm := 1,
    ins bs h := vI .vpextrd [(h.rm bs).vop h.vl, .v (reg4 h.r (regF bs h.k)) h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x16, w := some true, l := some false, reg := some false, v := false, imm := 1,
    ins bs h := vI .vpextrq [(h.rm bs).vop h.vl, .v (reg4 h.r (regF bs h.k)) h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x22, w := some true, l := some false, reg := some false, imm := 1,
    ins bs h := vI .vpinsrq [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop 128, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x38, w := some false, l := some true, reg := some false, imm := 1,
    ins bs h := vI .vinserti128 [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop 128, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x39, w := some false, l := some true, v := false, imm := 1,
    ins bs h := vI .vextracti128 [(h.rm bs).vop 128, .v (reg4 h.r (regF bs h.k)) h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)] }]

def vexBlocks : List VRow := vexCopies ++ vexWiden ++ vexParts

/-- aligned moves, duplication -/
def evexCopies : List ERow := [
  { map := 1, pp := 1, op := 0x6f, w := some false, v := false,
    ins bs h := vI .vmovdqa32 [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1) },
  { map := 1, pp := 1, op := 0x6f, w := some true, v := false,
    ins bs h := vI .vmovdqa64 [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1) },
  { map := 1, pp := 1, op := 0x7f, w := some true, reg := some false, v := false, mask := .none,
    ins bs h := vI .vmovdqa64 [h.op2 (h.rm bs h.full) h.vl, .v (h.reg bs) h.vl] },
  { map := 1, pp := 1, op := 0xd6, w := some true, ll := [0], reg := some false, v := false, mask := .none, unit := fun _ => 8,
    ins bs h := vI .vmovq [h.op2 (h.rm bs 8) 128, .v (h.reg bs) h.vl] },
  { map := 1, pp := 2, op := 0x12, w := some false, v := false,
    ins bs h := vI .vmovsldup [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1) },
  { map := 1, pp := 2, op := 0x16, w := some false, v := false,
    ins bs h := vI .vmovshdup [.v (h.reg bs) h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1) },
  { map := 1, pp := 2, op := 0x7e, w := some true, ll := [0], reg := some false, v := false, mask := .none, unit := fun _ => 8,
    ins bs h := vI .vmovq [.v (h.reg bs) h.vl, h.op2 (h.rm bs 8) 128] },
  { map := 1, pp := 3, op := 0x12, w := some true, v := false, unit := fun h => if h.ll = 0 then 8 else 16 * 2 ^ h.ll,
    ins bs h := vI .vmovddup [.v (h.reg bs) h.vl, h.op2 (h.rm bs (if h.ll = 0 then 8 else 16 * 2 ^ h.ll)) h.vl] h.aaa (h.z == 1#1) }]

/-- widening and narrowing -/
def evexWiden : List ERow := [
  { map := 2, pp := 1, op := 0x21, w := some false, reg := some false, v := false, unit := fun h => 4 * 2 ^ h.ll,
    ins bs h := vI .vpmovsxbd [.v (h.reg bs) h.vl, h.op2 (h.rm bs (4 * 2 ^ h.ll)) 128] h.aaa (h.z == 1#1) },
  { map := 2, pp := 1, op := 0x22, w := some false, reg := some false, v := false, unit := fun h => 2 * 2 ^ h.ll,
    ins bs h := vI .vpmovsxbq [.v (h.reg bs) h.vl, h.op2 (h.rm bs (2 * 2 ^ h.ll)) 128] h.aaa (h.z == 1#1) },
  { map := 2, pp := 1, op := 0x30, w := some false, reg := some false, v := false, unit := fun h => 8 * 2 ^ h.ll,
    ins bs h := vI .vpmovzxbw [.v (h.reg bs) h.vl, h.op2 (h.rm bs (8 * 2 ^ h.ll)) 128] h.aaa (h.z == 1#1) },
  { map := 2, pp := 1, op := 0x31, w := some false, reg := some false, v := false, unit := fun h => 4 * 2 ^ h.ll,
    ins bs h := vI .vpmovzxbd [.v (h.reg bs) h.vl, h.op2 (h.rm bs (4 * 2 ^ h.ll)) 128] h.aaa (h.z == 1#1) },
  { map := 2, pp := 1, op := 0x32, w := some false, v := false, unit := fun h => 2 * 2 ^ h.ll,
    ins bs h := vI .vpmovzxbq [.v (h.reg bs) h.vl, h.op2 (h.rm bs (2 * 2 ^ h.ll)) 128] h.aaa (h.z == 1#1) },
  { map := 2, pp := 1, op := 0x33, w := some false, reg := some false, v := false, unit := fun h => 8 * 2 ^ h.ll,
    ins bs h := vI .vpmovzxwd [.v (h.reg bs) h.vl, h.op2 (h.rm bs (8 * 2 ^ h.ll)) 128] h.aaa (h.z == 1#1) },
  { map := 2, pp := 1, op := 0x34, w := some false, reg := some false, v := false, unit := fun h => 4 * 2 ^ h.ll,
    ins bs h := vI .vpmovzxwq [.v (h.reg bs) h.vl, h.op2 (h.rm bs (4 * 2 ^ h.ll)) 128] h.aaa (h.z == 1#1) },
  { map := 2, pp := 2, op := 0x33, w := some false, ll := [2], reg := some true, v := false, mask := .none,
    ins bs h := vI .vpmovdw [h.op2 (h.rm bs h.full) 256, .v (h.reg bs) h.vl] }]

/-- broadcasts -/
def evexSpread : List ERow := [
  { map := 2, pp := 1, op := 0x58, w := some false, reg := some false, v := false, unit := fun _ => 4,
    ins bs h := vI .vpbroadcastd [.v (h.reg bs) h.vl, h.op2 (h.rm bs 4) 128] h.aaa (h.z == 1#1) },
  { map := 2, pp := 1, op := 0x5a, w := some false, ll := [1, 2], reg := some false, v := false, mask := .none, unit := fun _ => 16,
    ins bs h := vI .vbroadcasti32x4 [.v (h.reg bs) h.vl, h.op2 (h.rm bs 16) 128] },
  { map := 2, pp := 1, op := 0x7a, w := some false, reg := some true, v := false, also := fun _ h => h.x == 0#1,
    ins bs h := vI .vpbroadcastb [.v (h.reg bs) h.vl, (h.rm bs h.full).op0 32] h.aaa (h.z == 1#1) },
  { map := 2, pp := 1, op := 0x7c, w := some false, reg := some true, v := false, also := fun _ h => h.x == 0#1,
    ins bs h := vI .vpbroadcastd [.v (h.reg bs) h.vl, (h.rm bs h.full).op0 32] h.aaa (h.z == 1#1) }]

/-- insertion -/
def evexInsert : List ERow := [
  { map := 3, pp := 1, op := 0x22, w := some true, ll := [0], reg := some false, mask := .none, unit := fun _ => 8, imm := 1,
    ins bs h := vI .vpinsrq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs 8) 128, .imm ((bs.getD (h.rm bs 8).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x38, w := some false, ll := [1, 2], mask := .none, unit := fun _ => 16, imm := 1,
    ins bs h := vI .vinserti32x4 [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs 16) 128, .imm ((bs.getD (h.rm bs 16).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x38, w := some true, ll := [1, 2], unit := fun _ => 16, imm := 1,
    ins bs h := vI .vinserti64x2 [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs 16) 128, .imm ((bs.getD (h.rm bs 16).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1) },
  { map := 3, pp := 1, op := 0x3a, w := some true, ll := [2], reg := some true, imm := 1,
    ins bs h := vI .vinserti64x4 [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) 256, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1) }]

/-- extraction -/
def evexExtract : List ERow := [
  { map := 3, pp := 1, op := 0x16, w := some true, ll := [0], reg := some false, v := false, mask := .none, unit := fun _ => 8, imm := 1,
    ins bs h := vI .vpextrq [h.op2 (h.rm bs 8) h.vl, .v (h.reg bs) h.vl, .imm ((bs.getD (h.rm bs 8).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x39, w := some false, ll := [1, 2], v := false, mask := .none, unit := fun _ => 16, imm := 1,
    ins bs h := vI .vextracti32x4 [h.op2 (h.rm bs 16) 128, .v (h.reg bs) h.vl, .imm ((bs.getD (h.rm bs 16).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x39, w := some true, ll := [1, 2], v := false, mask := .none, unit := fun _ => 16, imm := 1,
    ins bs h := vI .vextracti64x2 [h.op2 (h.rm bs 16) 128, .v (h.reg bs) h.vl, .imm ((bs.getD (h.rm bs 16).fin 0#8).setWidth 64)] },
  { map := 3, pp := 1, op := 0x3b, w := some true, ll := [2], v := false, mask := .none, unit := fun _ => 32, imm := 1,
    ins bs h := vI .vextracti64x4 [h.op2 (h.rm bs 32) 256, .v (h.reg bs) h.vl, .imm ((bs.getD (h.rm bs 32).fin 0#8).setWidth 64)] }]

def evexBlocks : List ERow := evexCopies ++ evexWiden ++ evexSpread ++ evexInsert ++ evexExtract

end Isa.X86.Dec
