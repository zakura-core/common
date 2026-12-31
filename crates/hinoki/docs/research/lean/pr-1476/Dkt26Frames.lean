import Dkt26Names

/-!
Byte input correspondence for the streaming Hinoki transcript. The hash
backend remains a parameter. Its update laws express that streaming writes
and a single write of their concatenation hash the same input.
-/

namespace Dkt26Frames

abbrev Bytes := List UInt8

def littleEndian (width n : Nat) : Bytes :=
  (List.range width).map fun i => UInt8.ofNat (n / 256 ^ i)

private theorem littleEndian_succ (width n : Nat) :
    littleEndian (width + 1) n = UInt8.ofNat n :: littleEndian width (n / 256) := by
  have digits : (fun i => UInt8.ofNat (n / 256 ^ Nat.succ i)) =
      (fun i => UInt8.ofNat (n / 256 / 256 ^ i)) := by
    funext i
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
  simp only [littleEndian, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.pow_zero, Nat.div_one, Function.comp_def, digits]

private theorem littleEndian_inj {width a b : Nat} (ha : a < 256 ^ width)
    (hb : b < 256 ^ width) (eq : littleEndian width a = littleEndian width b) : a = b := by
  induction width generalizing a b with
  | zero =>
    simp only [Nat.pow_zero] at ha hb
    omega
  | succ width ih =>
    rw [littleEndian_succ, littleEndian_succ] at eq
    have ⟨byte, rest⟩ := List.cons.inj eq
    have modEq := congrArg UInt8.toNat byte
    simp only [UInt8.toNat_ofNat'] at modEq
    have divLt {n : Nat} (bound : n < 256 ^ (width + 1)) : n / 256 < 256 ^ width :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.pow_succ 256 width ▸ bound)
    have divEq := ih (divLt ha) (divLt hb) rest
    calc
      a = a % 256 + 256 * (a / 256) := (Nat.mod_add_div a 256).symm
      _ = b % 256 + 256 * (b / 256) := by rw [modEq, divEq]
      _ = b := Nat.mod_add_div b 256

theorem littleEndian_length (width n : Nat) : (littleEndian width n).length = width := by
  simp [littleEndian]

theorem littleEndian32_inj {a b : UInt32}
    (eq : littleEndian 4 a.toNat = littleEndian 4 b.toNat) : a = b :=
  UInt32.toNat_inj.mp (littleEndian_inj a.toBitVec.isLt b.toBitVec.isLt eq)

theorem littleEndian64_inj {a b : UInt64}
    (eq : littleEndian 8 a.toNat = littleEndian 8 b.toNat) : a = b :=
  UInt64.toNat_inj.mp (littleEndian_inj a.toBitVec.isLt b.toBitVec.isLt eq)

def domainBytes (label : Bytes) : Bytes := littleEndian 8 label.length ++ label

def header (marker : UInt8) (len : Nat) : Bytes := marker :: littleEndian 8 len

abbrev Frame := UInt8 × Bytes

def frameBytes (f : Frame) : Bytes := header f.1 f.2.length ++ f.2

/-- A sequence of length-framed inputs determines its markers and payloads. -/
theorem framesInjective {xs ys : List Frame}
    (fitsX : ∀ f ∈ xs, f.2.length < 256 ^ 8) (fitsY : ∀ f ∈ ys, f.2.length < 256 ^ 8)
    (eq : xs.flatMap frameBytes = ys.flatMap frameBytes) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [frameBytes, header] at eq
  | cons x xs ih =>
    cases ys with
    | nil => simp [frameBytes, header] at eq
    | cons y ys =>
      simp only [List.flatMap_cons, frameBytes, header, List.cons_append, List.append_assoc] at eq
      have ⟨marker, rest⟩ := List.cons.inj eq
      have ⟨lengthBytes, payloads⟩ := List.append_inj rest (by simp [littleEndian])
      have lengthEq := littleEndian_inj (fitsX x List.mem_cons_self)
        (fitsY y List.mem_cons_self) lengthBytes
      have ⟨payload, tail⟩ := List.append_inj payloads lengthEq
      simp only [List.cons.injEq]
      exact ⟨Prod.ext marker payload, ih (fun f h => fitsX f (List.mem_cons_of_mem _ h))
        (fun f h => fitsY f (List.mem_cons_of_mem _ h)) tail⟩

/-- Decode the domain label and frame boundaries from a complete framed input. -/
theorem domainAndFramesInjective {a b : Bytes} {xs ys : List Frame}
    (fitsA : a.length < 256 ^ 8) (fitsB : b.length < 256 ^ 8)
    (fitsX : ∀ f ∈ xs, f.2.length < 256 ^ 8) (fitsY : ∀ f ∈ ys, f.2.length < 256 ^ 8)
    (eq : domainBytes a ++ xs.flatMap frameBytes = domainBytes b ++ ys.flatMap frameBytes) :
    a = b ∧ xs = ys := by
  simp only [domainBytes, List.append_assoc] at eq
  have ⟨lengthBytes, rest⟩ := List.append_inj eq (by simp [littleEndian])
  have ⟨label, frames⟩ := List.append_inj rest (littleEndian_inj fitsA fitsB lengthBytes)
  exact ⟨label, framesInjective fitsX fitsY frames⟩

open Dkt26Names Dkt26Oracle MerkleOracle in
/-- Within a clean joint history, a finalized transcript digest identifies its
recorded domain and frames. This is the transcript digest used to seed work. -/
theorem digestNamesPrefix {P A H : Type} [DecidableEq H] (mentionsP : P → List H)
    (m : Memo P (DigestInput H) A H)
    (clean : anyStep (digestStep mentionsP DigestInput.mentions) m = false)
    {a b : Bytes} {xs ys : List Frame} (d : H)
    (fitsA : a.length < 256 ^ 8) (fitsB : b.length < 256 ^ 8)
    (fitsX : ∀ f ∈ xs, f.2.length < 256 ^ 8) (fitsY : ∀ f ∈ ys, f.2.length < 256 ^ 8)
    (left : (DigestInput.transcript (domainBytes a ++ xs.flatMap frameBytes), d) ∈ digestMemo m)
    (right : (DigestInput.transcript (domainBytes b ++ ys.flatMap frameBytes), d) ∈ digestMemo m) :
    a = b ∧ xs = ys := by
  have identity := cleanInj DigestInput.mentions (digestMemo m)
    (digestMemoClean mentionsP DigestInput.mentions m clean) _ _ d left right
  exact domainAndFramesInjective fitsA fitsB fitsX fitsY (DigestInput.transcript.inj identity)

def absorbBytes (bytes : Bytes) : Bytes := header 0 bytes.length ++ bytes

def sampleBytes (bytes : Bytes) : Bytes := header 1 bytes.length ++ bytes

def workBytes (label digest : Bytes) (bits : UInt32) (nonce : UInt64) : Bytes :=
  domainBytes label ++ digest ++ littleEndian 4 bits.toNat ++ littleEndian 8 nonce.toNat

inductive Event where
  | absorb (chunks : List Bytes)
  | sample (bytes : Bytes)
  | acceptedWork (nonce : UInt64)

def Event.bytes : Event → Bytes
  | .absorb chunks => absorbBytes chunks.flatten
  | .sample bytes => sampleBytes bytes
  | .acceptedWork nonce => absorbBytes (littleEndian 8 nonce.toNat)

def Event.frame : Event → Frame
  | .absorb chunks => (0, chunks.flatten)
  | .sample bytes => (1, bytes)
  | .acceptedWork nonce => (0, littleEndian 8 nonce.toNat)

theorem Event.bytes_eq_frame (e : Event) : e.bytes = frameBytes e.frame := by
  cases e <;> rfl

/-- Include the domain and the entire framed input in a typed prefix name. -/
def prefixName {H : Type} (label : Bytes) (events : List Event)
    (firstRoot secondRoot state : Option H) : Dkt26Names.Prefix H :=
  ⟨domainBytes label ++ (events.map Event.frame).flatMap frameBytes, firstRoot, secondRoot, state⟩

variable {S : Type} (update : S → Bytes → S)

def Event.apply (s : S) : Event → S
  | .absorb chunks => chunks.foldl update (update s (header 0 (chunks.map List.length).sum))
  | .sample bytes => update (update s (header 1 bytes.length)) bytes
  | .acceptedWork nonce =>
      let bytes := littleEndian 8 nonce.toNat
      update (update s (header 0 8)) bytes

variable (empty : ∀ s, update s [] = s)
variable (append : ∀ s x y, update (update s x) y = update s (x ++ y))

include empty append in
private theorem updateChunks (s : S) (chunks : List Bytes) :
    chunks.foldl update s = update s chunks.flatten := by
  induction chunks generalizing s with
  | nil => exact (empty s).symm
  | cons bytes chunks ih =>
    rw [List.foldl_cons, ih, append, List.flatten_cons]

include empty append in
theorem eventUpdate (s : S) (e : Event) : e.apply update s = update s e.bytes := by
  cases e with
  | absorb chunks =>
    rw [Event.apply, updateChunks update empty append, append]
    simp only [Event.bytes, absorbBytes, List.length_flatten]
  | sample bytes => exact append s _ _
  | acceptedWork nonce =>
    rw [Event.apply, append]
    simp only [Event.bytes, absorbBytes, littleEndian, List.length_map, List.length_range]

include empty append in
/-- Each vector contributes a single length header even if streamed in chunks. -/
theorem replay (s : S) (events : List Event) :
    events.foldl (Event.apply update) s = update s (events.flatMap Event.bytes) := by
  induction events generalizing s with
  | nil => exact (empty s).symm
  | cons event events ih =>
    rw [List.foldl_cons, eventUpdate update empty append, ih, append, List.flatMap_cons]

include empty append in
theorem prefixUpdate {H : Type} (start : S) (label : Bytes) (events : List Event)
    (firstRoot secondRoot state : Option H) :
    events.foldl (Event.apply update) (update start (domainBytes label)) =
      update start (prefixName label events firstRoot secondRoot state).bytes := by
  rw [replay update empty append, append]
  simp only [prefixName, List.flatMap_map, ← Event.bytes_eq_frame]

variable {H : Type}

/-- The transcript finalization feeding an XOF absorbs the sample marker and
length. The returned bytes enter the transcript only after the read. -/
def sample (finalize : S → H) (read : H → Nat → Bytes) (s : S) (len : Nat) : S × Bytes :=
  let marked := update s (header 1 len)
  let bytes := read (finalize marked) len
  (update marked bytes, bytes)

include append in
theorem sampleUpdate (finalize : S → H) (read : H → Nat → Bytes)
    (s : S) (len : Nat) (size : ∀ h, (read h len).length = len) :
    let bytes := read (finalize (update s (header 1 len))) len
    sample update finalize read s len = (update s (sampleBytes bytes), bytes) := by
  simp only [sample, append, sampleBytes, size]

include append in
/-- The work hasher first writes the domain, then the finalized transcript
digest, the difficulty, and the candidate nonce. -/
theorem workInputUpdate (start : S) (label digest : Bytes) (bits : UInt32) (nonce : UInt64) :
    update (update (update (update (update start (littleEndian 8 label.length)) label) digest)
      (littleEndian 4 bits.toNat)) (littleEndian 8 nonce.toNat) =
      update start (workBytes label digest bits nonce) := by
  simp only [append, workBytes, domainBytes]

#print axioms replay
#print axioms domainAndFramesInjective
#print axioms digestNamesPrefix
#print axioms prefixUpdate
#print axioms sampleUpdate
#print axioms workInputUpdate

end Dkt26Frames
