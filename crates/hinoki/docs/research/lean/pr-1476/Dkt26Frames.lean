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

def domainBytes (label : Bytes) : Bytes := littleEndian 8 label.length ++ label

def header (marker : UInt8) (len : Nat) : Bytes := marker :: littleEndian 8 len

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

/-- Include the domain and the entire framed input in a typed prefix name. -/
def prefixName {H : Type} (label : Bytes) (events : List Event)
    (firstRoot secondRoot state : Option H) : Dkt26Names.Prefix H :=
  ⟨domainBytes label ++ events.flatMap Event.bytes, firstRoot, secondRoot, state⟩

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
  rfl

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
#print axioms prefixUpdate
#print axioms sampleUpdate
#print axioms workInputUpdate

end Dkt26Frames
