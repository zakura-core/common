/- After W375ScaleFiber. Expose one anchor group at a time while
   keeping the extended target fixed. Completions may use zero scales.
   Only accepted vectors are counted in the probability experiment. -/
import W375ScaleFiber
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer
variable {F : Type} [Field F] [IsCharP F 2]
set_option maxHeartbeats 800000

structure Group (F : Type) [Field F] where
  p : Public Data F
  g : Claim Data F
  b : Vec F
  qs : List (Q F)
  small : qs.length ≤ 1264

namespace Group
variable (G : Group F)

def complete (v : Scales F) := CoversRows G.qs (matrix (setScales G.p v))
def redundant (i : Pad) (v : Scales F) := CoversRows G.qs (col G.p v i)
def inside (v : Scales F) := key G.p G.g v = G.b

def extendible (n : Nat) (w : Scales F) :=
  ∃ u, prior G.p n u = w ∧ G.inside u ∧ G.complete u

def first (i : Pad) (v : Scales F) :=
  G.extendible i.val (prior G.p i.val v) ∧
    ¬G.extendible (i.val+1) (prior G.p (i.val+1) v)

omit [IsCharP F 2] in
theorem locate (v : Scales F)
    (base : ∃ u, G.inside u ∧ G.complete u)
    (bad : ¬G.complete v) : ∃ i, G.first i v := by
  have endFail : ¬G.extendible 2048 (prior G.p 2048 v) := by
    rintro ⟨u,e,_,h⟩
    have eq (w : Scales F) : prior G.p 2048 w = w := by
      funext j; exact ite_eq_left (G.p.mixer.anchor j).isLt
    rw [eq,eq] at e
    exact bad (e ▸ h)
  suffices h : ∀ n ≤ 2048, ¬G.extendible n (prior G.p n v) → ∃ i, G.first i v from
    h 2048 (Nat.le_refl _) endFail
  intro n
  induction n with
  | zero =>
    obtain ⟨u,hu⟩ := base
    exact fun _ no => (no ⟨u,by funext j; simp [prior],hu⟩).elim
  | succ n ih =>
    intro hn fail
    by_cases h : G.extendible n (prior G.p n v)
    · exact ⟨⟨n,by omega⟩,h,fail⟩
    exact ih (by omega) h

-- Outside an extendible prefix the line is constant.
open scoped Classical in
noncomputable def pickFrom (i : Pad) (w v : Scales F) :=
  if h : G.extendible i.val w then Classical.choose h else v

noncomputable def pick (i : Pad) (v : Scales F) := G.pickFrom i (prior G.p i.val v) v

noncomputable def pivotAt (i : Pad) (v : Scales F) := splice G.p i (G.pick i v) v

omit [IsCharP F 2] in
theorem chosen (i : Pad) (v : Scales F) (h : G.extendible i.val (prior G.p i.val v)) :
    prior G.p i.val (G.pick i v) = prior G.p i.val v ∧
      G.inside (G.pick i v) ∧ G.complete (G.pick i v) := by
  unfold pick pickFrom; rw [dite_eq_left h]; exact Classical.choose_spec h

omit [IsCharP F 2] in
theorem keeps (i : Pad) (v : Scales F) (hv : G.inside v) : G.inside (G.pivotAt i v) := by
  apply Eq.trans (keySplice G.p G.g i (G.pick i v) v _) hv
  by_cases h : G.extendible i.val (prior G.p i.val v)
  · exact (G.chosen i v h).2.1.trans hv.symm
  simp [pick,pickFrom,h]

theorem away (i : Pad) (v : Scales F) (x : F) :
    Away G.p i (line (G.pivotAt i v) v x) v := by
  intro j ne
  simp only [line,pivotAt,splice,ite_eq_right ne]; grind

theorem stable (i : Pad) (v : Scales F) (x : F) :
    G.pivotAt i (line (G.pivotAt i v) v x) = G.pivotAt i v := by
  let w := line (G.pivotAt i v) v x
  have eq := priorAway _ _ _ _ (G.away i v x)
  by_cases h : G.extendible i.val (prior G.p i.val v)
  · have same : G.pick i w = G.pick i v := by
      unfold pick w; rw [eq]; simp only [pickFrom,dite_eq_left h]
    change G.pivotAt i w = _
    funext j; unfold pivotAt splice; rw [same]
    split
    next => rfl
    next ne => exact G.away i v x j ne
  have z : G.pivotAt i v = v := by funext j; simp [pivotAt,splice,pick,pickFrom,h]
  rw [z,show line v v x = v by funext j; unfold line; grind,z]

theorem included (u v : Scales F) (h : G.complete u) :
    Contains G.qs (matrix (setScales G.p u)) (diffMap (setScales G.p u) v) := by
  intro r
  rw [show diffMap (setScales G.p u) v r = fun q =>
    signal (setScales G.p u).mixer (fun i => (u i + v i)*r (G.p.mixer.anchor i)) q.row
    by funext q; exact diffSignal _ _ _ q]
  exact h _

-- A pad that is itself determined by the rows cannot be deleted.
-- Its column can still be replaced without reducing the span.
def invariantAt (i : Pad) :=
  ∀ u v, G.inside u → G.inside v → Away G.p i u v → G.complete u → G.complete v

theorem determined (i : Pad)
    (read : ∀ z w : Z F, (∀ q ∈ G.qs, dot z q.row = dot w q.row) → z (.inl i) = w (.inl i)) :
    G.invariantAt i := by
  intro u v _ _ awayAt cover z
  let lift := fun (s : Scales F) (r : Pads F) => mix (setScales G.p s).mixer (fun _ => 0) r
  let y := fun j => z j + (lift u (fun _ => z (.inl i)) j + lift v (fun _ => z (.inl i)) j)
  obtain ⟨r,hr⟩ := cover y
  have eq : r i = z (.inl i) := by
    have h := read (lift u r) y hr
    simp only [y,lift,mix] at h; grind
  have entry (j : Addr Data) : lift v r j + lift u r j = z j + y j := by
    cases j with
    | inl => simp only [y,lift,mix]; grind
    | inr d =>
      simp only [y,lift,mix,setScales]
      by_cases h : G.p.mixer.anchor d = i
      · rw [h,eq]; grind
      · rw [awayAt d h]; grind
  have rowsEq (l : R F) : dot (lift v r) l + dot (lift u r) l = dot z l + dot y l := by
    induction l with
    | nil => rfl
    | cons h l ih =>
      obtain ⟨j,c⟩ := h
      have e := entry j
      simp only [dot]; grind
  refine ⟨r,?_⟩
  intro q hq
  have h := rowsEq q.row
  have e : dot (lift u r) q.row = dot y q.row := hr q hq
  change dot (lift v r) q.row = dot z q.row
  grind

omit [IsCharP F 2] in
theorem neverFirst (i : Pad) (safe : G.invariantAt i) (v : Scales F) (hv : G.inside v) :
    ¬G.first i v := by
  rintro ⟨⟨u,h,hu,ok⟩,bad⟩
  have hw : G.inside (splice G.p i v u) :=
    (keySplice G.p G.g i v u (hv.trans hu.symm)).trans hu
  apply bad
  refine ⟨_,?_,hw,safe _ _ hu hw (fun j ne => by simp [splice,ne]) ok⟩
  funext j
  unfold prior
  split
  next lt =>
    by_cases eq : G.p.mixer.anchor j = i
    · simp [splice,eq]
    have small : (G.p.mixer.anchor j).val < i.val := by
      have ne : (G.p.mixer.anchor j).val ≠ i.val := fun e => eq (Fin.ext e)
      omega
    simpa only [splice,ite_eq_right eq,prior,ite_eq_left small] using congrFun h j
  next => rfl

theorem uniqueLoss (i : Pad) (v : Scales F) (hv : G.inside v) (x y : F)
    (hx : G.first i (line (G.pivotAt i v) v x))
    (hy : G.first i (line (G.pivotAt i v) v y)) : x = y := by
  let u := G.pick i v
  have good := hx.1
  rw [priorAway _ _ _ _ (G.away i v x)] at good
  have hu := G.chosen i v good
  let w := splice G.p i v u
  have same : Away G.p i u w := fun j ne => by simp [w,splice,ne]
  apply columnLoss G.p G.qs i u w same (G.included u w hu.2.2) x y
  intro t ht inc
  have h : G.first i (line (G.pivotAt i v) v t) := ht.elim (fun a => a.symm ▸ hx) (fun a => a.symm ▸ hy)
  apply h.2
  refine ⟨line u w t,?_,?_,?_⟩
  · funext j
    unfold prior
    split
    next lt =>
      by_cases eq : G.p.mixer.anchor j = i
      · simp only [line,pivotAt,splice,w,eq,ite_true,u]
      have lt' : (G.p.mixer.anchor j).val < i.val := by
        have ne : (G.p.mixer.anchor j).val ≠ i.val := fun e => eq (Fin.ext e)
        omega
      have e := congrFun hu.1 j
      simp only [prior,ite_eq_left lt'] at e
      rw [G.away i v t j eq]
      simp only [line,w,splice,ite_eq_right eq,u]; grind
    next => rfl
  · have e := keySplice G.p G.g i v u (hv.trans hu.2.1.symm)
    exact (keyLine G.p G.g u w t e.symm).trans (e.trans hu.2.1)
  · intro z
    obtain ⟨r,hr⟩ := hu.2.2 z
    obtain ⟨a,ha⟩ := inc r
    exact ⟨a,fun q hq => (ha q hq).trans (hr q hq)⟩

end Group
end Layer.Direct
