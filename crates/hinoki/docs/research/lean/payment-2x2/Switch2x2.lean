/-
Switch2x2 • Lean 4.24.0 • Std only • imports Fold15LList2
Run from the directory gen_level2.py fills: LEAN_PATH=. lean -DwarningAsError=true Switch2x2.lean

The switch to the second tree for the 2x2 payment key, after the level of
`Level2x2.lean`. `Fold15LSwitch` and `Fold15LList2` are `Fold15Switch` and
`Fold15List2` written against the last fold's part (`Fold15L`, five DEEP
samples) at this key's numbers: 37 distinct first-tree rows at agreement
`a + 4 * 64 = 32,589` of 2^18, 1 + 2 + 37 = 40 batched equations, 18 bits
of query work and 9 bits of batch work.

* `key2x2`: the second level's list. 2^16 rows, sixteen lanes of 249
  coefficients, agreement 4,104, at most 428 members, by the secant
  through 26 and 27 (margin 9,984; the numbers are those of the Rust's
  `johnson` at this size, computed by hand and not read from a run).
* `switch2x2`: from the state after the last fold's weights
  (`Fold15LRounds.Doomed3` at fold 3) the second level starts doomed
  except on `2^-206 + 2^-129 + 1/q` of the tapes, with the second level's
  list defined from the word under the second root and no hypothesis on
  its size.

What remains for a `beepOpeningSound` at this size: the second level's
own folds and final check (2^16 rows, 28 queries; its DEEP sample counts
are not worked out here), the oracle forms of the level, the switch and
the second level, the binding points (`Fold15Init`), partial rows and the
digest oracle. `Level2x2.level2x2` ends at `Fold15LRounds.Pass3`, which is
the negation of the `Doomed3` this file starts from.
-/
import Fold15LList2

namespace Switch2x2
open Lean.Grind Fold15L AdaptiveL AgreementLossL Fold15LSwitch Fold15LList2
variable {K : Type} [Field K] [IsCharP K 2]

/-- The 2x2 payment key's second level: 65,536 rows, lane degree 249,
agreement 4,104, list 428. -/
theorem key2x2 : Level2 65536 249 4104 428 52 702 :=
  ⟨fun m => by have h := secantAt 26 m; omega, by decide, by decide⟩

theorem numbers :
    428 ≤ 2^9 ∧ 249*16 = 3984 ∧ 1+2+37 = 40 ∧ a + 4*64 = 32589 ∧ n = 262144 ∧
    65536*702 + 429*428*248 + 9984 = 52*(429*4104) := by decide

/-- The switch after the 2x2 key's last fold. -/
theorem switch2x2 [DecidableEq K] {U : Type}
    (code : List K)
    (code2 : List K) (nz2 : ∀ c ∈ code2, c ≠ 0) (fits : 249 ≤ 2^code2.length)
    (messages : List (Fin 3984 → K)) (uniq : messages.Nodup)
    (rs2 : List K) (nr2 : rs2.length = 65536) (dr2 : rs2.Nodup)
    (recv2 : K → Fin 16 → K)
    (work : List U) (pass1 pass2 : U → Bool)
    (word : work.length = 2^64)
    (gate1 : (work.filter pass1).length ≤ 2^46) (gate2 : (work.filter pass2).length ≤ 2^55)
    (lanes : Nat) (deep : List K) (geometry : geometry5 3984 1 lanes deep.length)
    (nc : ∀ c ∈ code, c ≠ 0) (depth : code.length = 12)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = q)
    (rs : List K) (dr : rs.Nodup) (nr : rs.length = n)
    (recv delta : K → Fin 1 → K) (w d : Fin 3984 → K) (target : K)
    (s5 : List K) (responses diff : Fin 5 → K) (constant square x : K) (gs6 : List K)
    (doomed : Fold15LRounds.Doomed3 3984 1 lanes code deep rs recv delta w d target 3
      s5 responses diff constant square x gs6)
    (cl : List K → Fin 2 → K) :
    let cs := list2 249 3984 4104 code2 recv2 messages rs2
    let last := combine (Fold15LRounds.eqsAt 3984 lanes deep w d target s5 responses diff
      constant square x) gs6
    let tapes := pairs (tuples dom 2)
      (pairs (pairs work (arr rs 37)) (pairs work (tuples dom (1+2+37))))
    let event := fun t : List K × (U × List K) × (U × List K) =>
      pass1 t.2.1.1 && pass2 t.2.2.1 &&
        passB 3984 code cs last.1 last.2 2 (fun r => lin (recv r) (delta r) x 0)
          (fun _ => true) t.1 (cl t.1) t.2.1.2 t.2.2.2
    2^206 * 2^129 * q * (tapes.filter event).length ≤
      (2^129 * q + 2^206 * q + 2^206 * 2^129) * tapes.length :=
  switchWithList key2x2 (by decide) 3984 code (by decide) code2 nz2 fits messages uniq rs2 nr2
    dr2 recv2 work pass1 pass2 word gate1 gate2 lanes deep geometry nc depth dom nd sz rs dr nr
    recv delta w d target s5 responses diff constant square x gs6 doomed cl

#print axioms key2x2
#print axioms numbers
#print axioms switch2x2
end Switch2x2
