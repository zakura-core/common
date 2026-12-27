import Isa.Contract
import Isa.Sym.Trie
/-!
# Well-formed contracts

`Valid` says little of a contract whose cells lie in no region, whose alignments can't be met, or whose
exit is not named.  The symbolic executor returns well-formed contracts only (`Sym.check_wellFormed`).
-/
namespace Isa
open Core X86 Sym

def distinct : List Nat → Trie Unit → Bool
  | [], _ => true
  | k :: r, t => (t.get k).isNone && distinct r (t.set k ())

def Place.key : Place → Nat
  | .reg l => 2 * l
  | .cell b k => 2 * (b + 1024 * k) + 1

def Place.inside (rs : List Region) : Place → Bool
  | .reg l => Nat.blt l Loc.count
  | .cell b k => rs.any fun r => Nat.beq r.base b && Nat.blt r.lo (8 * k + 8) && Nat.blt (8 * k) r.hi

def alignsAgree : List (Nat × Nat × Nat) → Bool
  | [] => true
  | a :: r => r.all (fun b => !Nat.beq a.1 b.1 || Nat.beq (a.2.2 % min a.2.1 b.2.1) (b.2.2 % min a.2.1 b.2.1)) && alignsAgree r

/-- Regions are small, not empty and not on data blocks; alignments are to powers of two and can be met
together; every place is a register or has a byte in a region; the precondition names a place once (a
saved MXCSR twice) and an input once; the postcondition names a place once; the exit is an instruction or
an input. -/
def Contract.wellFormed (c : Contract) (p : Program) : Bool :=
  c.regions.all (fun r => Nat.ble p.data.length r.base && Nat.blt r.base (2 ^ 32) && Nat.blt r.lo r.hi && Nat.ble r.hi (2 ^ 32)) &&
  c.aligns.all (fun a => Nat.ble p.data.length a.1 && Nat.beq (2 ^ 32 % a.2.1) 0 && Nat.blt a.2.2 a.2.1) &&
  alignsAgree c.aligns &&
  c.pre.all (·.1.inside c.regions) && c.post.all (·.1.inside c.regions) &&
  distinct (c.pre.filterMap fun | (_, .low _ _) => none | (pl, _) => some pl.key) .empty &&
  distinct (c.pre.filterMap fun | (_, .inp i) => some i | _ => none) .empty &&
  distinct (c.post.map (·.1.key)) .empty &&
  (match c.exit with | .code _ | .inp _ => true | _ => false)

end Isa
