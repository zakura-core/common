import Machine.ScanStep

/-! AVX2 micro-operations for single-element products. -/
namespace Kernels.BinaryField.X86.Single
open Isa Isa.Core Machine

def lanes {α : Type} (d : Nat) (lo hi zero : α) : List (Loc × α) :=
  [(.v d 0, lo), (.v d 1, hi), (.v d 2, zero), (.v d 3, zero),
   (.v d 4, zero), (.v d 5, zero), (.v d 6, zero), (.v d 7, zero)]

def vec (d : Nat) (lo hi : E) := regs (lanes d lo hi (.c 0))

def mix (d a b : Nat) :=
  let lane := fun i => E.xor (.reg (.v a i)) (.reg (.v b i))
  vec d (lane 0) (lane 1)

def product (d a i b j : Nat) :=
  let op := fun o => E.op2 o (.reg (.v a i)) (.reg (.v b j))
  vec d (op .clmulLo) (op .clmulHi)

def load (offset : W) (size align d high : Nat) : Micro :=
  { acc := some { addr := .add (.reg 7) (.c offset), size, align, load := true },
    sets := lanes d (.m 0) (.m high) (.c 0) }

def constant := regs [(0, (E.c 0x87).ext 0 32)]
def shuffle (r : Nat) := X86.Vec.pack 32 (fun i => (E.reg (.v r 1)).ext (32*i) 32) 0
def zeros := X86.Vec.pack 8 (fun _ => .c 0) 0
def shifted (r : Nat) := X86.Vec.pack 8 (fun i => (E.reg (.v r 0)).ext (8*i) 8) 0

def store : Micro :=
  { acc := some { addr := .add (.reg 2) (.c 0), size := 16, align := 16,
                  store := [.reg (.v 0 0), .reg (.v 0 1)] } }

end Kernels.BinaryField.X86.Single
