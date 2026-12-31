import Dkt26Frames

/-!
The work and single field draw of a BEEP fold, at the byte inputs of the
pinned Rust implementation. The ideal memo supplies the digest replies.
-/

namespace Dkt26Attempts

open Dkt26Frames Dkt26Names Dkt26Oracle MerkleOracle OracleRounds

abbrev Digest := { b : Bytes // b.length = 32 }

def openingLabel : Bytes := "Halo2 BEEP opening v1".toUTF8.data.toList
def workLabel : Bytes := "Halo2 BitZ opening proof of work v1".toUTF8.data.toList

private def personalization : Bytes := "HinokiS1".toUTF8.data.toList

/-- The unkeyed BLAKE2s parameter block used for a transcript or work. -/
def personalizedParams : Bytes := [32, 0, 1, 1] ++ List.replicate 20 0 ++ personalization

private def xofOffset (index : UInt32) : Bytes :=
  littleEndian 6 ((2 ^ 16 - 1) * 2 ^ 32 + index.toNat)

/-- The root created by `Reader::new(&[], transcript_digest)`. -/
def xofRootParams : Bytes :=
  [32, 0, 1, 1] ++ littleEndian 4 0 ++ xofOffset 0 ++ [0, 0] ++ List.replicate 16 0

/-- `output_params(index)` with unknown XOF length and a 32-byte block. -/
def xofBlockParams (index : UInt32) : Bytes :=
  [32, 0, 0, 0] ++ littleEndian 4 32 ++ xofOffset index ++ [0, 32] ++ List.replicate 16 0

structure HashInput where
  params : Bytes
  message : Bytes
  deriving DecidableEq

def workInput (seed : Digest) (bits : UInt32) (nonce : UInt64) : HashInput :=
  ⟨personalizedParams, workBytes workLabel seed.val bits nonce⟩

def xofRootKey (seed : Digest) : DigestInput Digest := .expansion seed xofRootParams

def foldChallengeInput (readerRoot : Digest) : HashInput :=
  ⟨xofBlockParams 0, readerRoot.val⟩

/-- A fold samples one field from the first 16 bytes of output block zero. -/
def foldChallengeBytes (block : Digest) : Bytes := block.val.take 16

theorem foldChallengeBytes_length (block : Digest) : (foldChallengeBytes block).length = 16 := by
  simp [foldChallengeBytes, block.property]

private def nonceFrame (nonce : UInt64) : Frame := (0, littleEndian 8 nonce.toNat)

structure FoldAttempt where
  frames : List Frame
  nonce : UInt64
  deriving DecidableEq

def FoldAttempt.Valid (a : FoldAttempt) : Prop := ∀ f ∈ a.frames, f.2.length < 256 ^ 8

def FoldAttempt.workPrefix (a : FoldAttempt) : Bytes :=
  domainBytes openingLabel ++ a.frames.flatMap frameBytes

def FoldAttempt.samplingPrefix (a : FoldAttempt) : Bytes :=
  domainBytes openingLabel ++ (a.frames ++ [nonceFrame a.nonce]).flatMap frameBytes

/-- `check_work` absorbs the nonce and `field()` appends the 16-byte sample header. -/
def FoldAttempt.sampleSeedInput (a : FoldAttempt) : Bytes := a.samplingPrefix ++ header 1 16

theorem sampleSeedBytes (a : FoldAttempt) :
    a.sampleSeedInput = a.workPrefix ++ absorbBytes (littleEndian 8 a.nonce.toNat) ++ header 1 16 := by
  simp [FoldAttempt.sampleSeedInput, FoldAttempt.workPrefix, FoldAttempt.samplingPrefix,
    nonceFrame, frameBytes, absorbBytes, List.append_assoc]

def FoldAttempt.name (roots : List Frame → Option Digest × Option Digest) (a : FoldAttempt) :
    Prefix Digest :=
  ⟨a.samplingPrefix, (roots a.frames).1, (roots a.frames).2, none⟩

theorem FoldAttempt.nameCap (roots : List Frame → Option Digest × Option Digest) (a : FoldAttempt) :
    (a.name roots).mentions.length ≤ 2 := Prefix.rootsCap _ rfl

private theorem openingLabelFits : openingLabel.length < 256 ^ 8 := by decide

private theorem nonceFramesFit {a : FoldAttempt} (ok : a.Valid) :
    ∀ f ∈ a.frames ++ [nonceFrame a.nonce], f.2.length < 256 ^ 8 := by
  intro f h
  rcases List.mem_append.mp h with earlier | last
  · exact ok f earlier
  · rw [List.mem_singleton.mp last]
    simp [nonceFrame, littleEndian_length]

private theorem attemptEq {a b : FoldAttempt} (prefixEq : a.frames = b.frames)
    (nonceEq : a.nonce = b.nonce) : a = b := by
  cases a
  cases b
  cases prefixEq
  cases nonceEq
  rfl

theorem samplingPrefixInjective {a b : FoldAttempt} (validA : a.Valid) (validB : b.Valid)
    (eq : a.samplingPrefix = b.samplingPrefix) : a = b := by
  have frames := (domainAndFramesInjective openingLabelFits openingLabelFits
    (nonceFramesFit validA) (nonceFramesFit validB) eq).2
  have ⟨prefixEq, nonceEq⟩ := List.append_inj' frames rfl
  exact attemptEq prefixEq (littleEndian64_inj (congrArg Prod.snd (List.cons.inj nonceEq).1))

theorem workInputInjective {d e : Digest} {bits bits' : UInt32} {nonce nonce' : UInt64}
    (eq : workInput d bits nonce = workInput e bits' nonce') :
    d = e ∧ bits = bits' ∧ nonce = nonce' := by
  have msg := congrArg HashInput.message eq
  simp only [workInput, workBytes, List.append_assoc, List.append_cancel_left_eq] at msg
  have ⟨digest, args⟩ := List.append_inj msg (d.property.trans e.property.symm)
  have ⟨width, counter⟩ := List.append_inj args (by simp only [littleEndian_length])
  exact ⟨Subtype.ext digest, littleEndian32_inj width, littleEndian64_inj counter⟩

abbrev DigestMemo := List (DigestInput Digest × Digest)

/-- A recorded transcript finalization used as a work seed. -/
structure WorkLink (m : DigestMemo) (a : FoldAttempt) where
  seed : Digest
  recorded : (.transcript a.workPrefix, seed) ∈ m

/-- The two digest draws upstream of the fold's output-block request. -/
structure ChallengeLink (m : DigestMemo) (a : FoldAttempt) where
  seed : Digest
  readerRoot : Digest
  sampled : (.transcript a.sampleSeedInput, seed) ∈ m
  expanded : (xofRootKey seed, readerRoot) ∈ m

/-- Equal recorded work inputs select one attempt and one difficulty. -/
theorem workAttemptIdentity {m : DigestMemo} (clean : Clean DigestInput.mentions m)
    {a b : FoldAttempt} (validA : a.Valid) (validB : b.Valid)
    (left : WorkLink m a) (right : WorkLink m b) {bits bits' : UInt32}
    (eq : workInput left.seed bits a.nonce = workInput right.seed bits' b.nonce) :
    a = b ∧ bits = bits' := by
  obtain ⟨seed, diff, nonce⟩ := workInputInjective eq
  have source := cleanInj DigestInput.mentions m clean _ _ left.seed left.recorded
    (seed.symm ▸ right.recorded)
  have frames := (domainAndFramesInjective openingLabelFits openingLabelFits validA validB
    (DigestInput.transcript.inj source)).2
  exact ⟨attemptEq frames nonce, diff⟩

/-- Equal recorded output-block inputs select one fold attempt. This follows
the XOF root and then the marked transcript finalization in the clean memo. -/
theorem challengeAttemptIdentity {m : DigestMemo} (clean : Clean DigestInput.mentions m)
    {a b : FoldAttempt} (validA : a.Valid) (validB : b.Valid)
    (left : ChallengeLink m a) (right : ChallengeLink m b)
    (eq : foldChallengeInput left.readerRoot = foldChallengeInput right.readerRoot) :
    a = b := by
  have root : left.readerRoot = right.readerRoot := Subtype.ext (congrArg HashInput.message eq)
  have xof := cleanInj DigestInput.mentions m clean _ _ left.readerRoot left.expanded
    (root.symm ▸ right.expanded)
  have seed : left.seed = right.seed := (DigestInput.expansion.inj xof).1
  have source := cleanInj DigestInput.mentions m clean _ _ left.seed left.sampled
    (seed.symm ▸ right.sampled)
  exact samplingPrefixInjective validA validB
    (List.append_cancel_right (DigestInput.transcript.inj source))

/-- A memoized digest input has one answer. -/
def Functional (m : DigestMemo) : Prop :=
  ∀ p x y, (p, x) ∈ m → (p, y) ∈ m → x = y

private def DigestMemoInvariant {P A : Type} (m : Memo P (DigestInput Digest) A Digest) : Prop :=
  Functional (digestMemo m) ∧ ∀ d a, ((.inr d, true), a) ∉ m

private theorem noMemoEntry {Q U : Type} [DecidableEq Q] (m : List (Q × U)) (q : Q)
    (fresh : look m q = none) (u : U) : (q, u) ∉ m := by
  induction m with
  | nil => simp
  | cons e m ih =>
    obtain ⟨p, value⟩ := e
    by_cases eq : p = q
    · simp [look, eq] at fresh
    · simp only [look, if_neg eq] at fresh
      have noHead : (q, u) ≠ (p, value) := fun e => eq (Prod.mk.inj e).1.symm
      simp [noHead, ih fresh]

private theorem digestInsert {P A : Type} [DecidableEq P]
    (m : Memo P (DigestInput Digest) A Digest) (invariant : DigestMemoInvariant m)
    (q : Point P (DigestInput Digest)) (canonical : ∀ d, q.1 = .inr d → q.2 = false)
    (fresh : look m q = none) (a : A × Digest) : DigestMemoInvariant ((q, a) :: m) := by
  obtain ⟨point, side⟩ := q
  constructor
  · cases point with
    | inl p => exact invariant.1
    | inr d =>
      have sideFalse : side = false := canonical d rfl
      subst side
      have absent (v : Digest) : (d, v) ∉ digestMemo m := by
        intro seen
        obtain ⟨⟨⟨key, tag⟩, pair⟩, present, entry⟩ := List.mem_filterMap.mp seen
        cases key with
        | inl p => cases entry
        | inr key =>
          have same := (Prod.mk.inj (Option.some.inj entry)).1
          subst key
          cases tag
          · exact noMemoEntry m (.inr d, false) fresh pair present
          · exact invariant.2 d pair present
      intro key x y hx hy
      change (key, x) ∈ (d, a.2) :: digestMemo m at hx
      change (key, y) ∈ (d, a.2) :: digestMemo m at hy
      rcases List.mem_cons.mp hx with xHead | xTail <;>
        rcases List.mem_cons.mp hy with yHead | yTail
      · exact (Prod.mk.inj xHead).2.trans (Prod.mk.inj yHead).2.symm
      · exact (absent y ((Prod.mk.inj xHead).1 ▸ yTail)).elim
      · exact (absent x ((Prod.mk.inj yHead).1 ▸ xTail)).elim
      · exact invariant.1 key x y xTail yTail
  · intro key reply present
    rcases List.mem_cons.mp present with same | earlier
    · cases same
      cases canonical key rfl
    · exact invariant.2 key reply earlier

private theorem digestAsk {P A : Type} [DecidableEq P]
    (q : Point P (DigestInput Digest)) (canonical : ∀ d, q.1 = .inr d → q.2 = false)
    (next : A × Digest → Strat (Point P (DigestInput Digest)) (A × Digest))
    (preserves : ∀ a m t, DigestMemoInvariant m → DigestMemoInvariant (run (next a) m t))
    (m : Memo P (DigestInput Digest) A Digest) (t : List (A × Digest))
    (invariant : DigestMemoInvariant m) :
    DigestMemoInvariant (run (.ask q next) m t) := by
  cases hit : look m q with
  | some a =>
    rw [runSome q next m t a hit]
    exact preserves a m t invariant
  | none =>
    cases t with
    | nil =>
      rw [runNil q next m hit]
      exact invariant
    | cons a t =>
      rw [runCons q next m a t hit]
      exact preserves a ((q, a) :: m) t (digestInsert m invariant q canonical hit a)

private theorem typedRunInvariant {P A : Type} [DecidableEq P]
    (s : Strategy P (DigestInput Digest) A Digest) (m : Memo P (DigestInput Digest) A Digest)
    (t : List (A × Digest)) (invariant : DigestMemoInvariant m) :
    DigestMemoInvariant (run s.joint m t) := by
  induction s generalizing m t with
  | done => exact invariant
  | work p next ih =>
    exact digestAsk (.inl p, false) (fun _ _ => rfl) _ (fun a => ih a.1) m t invariant
  | challenge p next ih =>
    exact digestAsk (.inl p, true) (fun _ impossible => nomatch impossible) _
      (fun a => ih a.1) m t invariant
  | digest d next ih =>
    exact digestAsk (.inr d, false) (fun _ _ => rfl) _ (fun a => ih a.2) m t invariant

theorem typedRunFunctional {P A : Type} [DecidableEq P]
    (s : Strategy P (DigestInput Digest) A Digest) (t : List (A × Digest)) :
    Functional (digestMemo (run s.joint [] t)) := by
  have empty : DigestMemoInvariant ([] : Memo P (DigestInput Digest) A Digest) := by
    simp [DigestMemoInvariant, Functional, digestMemo]
  exact (typedRunInvariant s [] t empty).1

/-- Once the difficulty is read from the fold policy at the prefix, work and
challenge keys name the same attempts in a clean functional digest memo. -/
theorem foldPairIdentity {m : DigestMemo} (clean : Clean DigestInput.mentions m)
    (functional : Functional m) (difficulty : List Frame → UInt32)
    {a b : FoldAttempt} (validA : a.Valid) (validB : b.Valid)
    (workA : WorkLink m a) (workB : WorkLink m b)
    (drawA : ChallengeLink m a) (drawB : ChallengeLink m b) :
    workInput workA.seed (difficulty a.frames) a.nonce =
      workInput workB.seed (difficulty b.frames) b.nonce ↔
        foldChallengeInput drawA.readerRoot = foldChallengeInput drawB.readerRoot := by
  constructor
  · intro eq
    have same := (workAttemptIdentity clean validA validB workA workB eq).1
    subst b
    have seed := functional _ _ _ drawA.sampled drawB.sampled
    have root := functional _ _ _ drawA.expanded (seed.symm ▸ drawB.expanded)
    rw [root]
  · intro eq
    have same := challengeAttemptIdentity clean validA validB drawA drawB eq
    subst b
    rw [functional _ _ _ workA.recorded workB.recorded]

theorem blockAndRootParametersDistinct :
    xofRootParams ≠ xofBlockParams 0 := by decide

theorem workAndExpansionParametersDistinct :
    personalizedParams ≠ xofRootParams ∧ personalizedParams ≠ xofBlockParams 0 := by decide

#print axioms workAttemptIdentity
#print axioms challengeAttemptIdentity
#print axioms typedRunFunctional
#print axioms foldPairIdentity

end Dkt26Attempts
