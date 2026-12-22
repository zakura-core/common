/- After W375FixedPrefix. A fresh column can be corrected on all
   earlier rows before it is used for the next response. -/
import W375FixedPrefix
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def column (p : Public Data F) (v : Scales F) (i : Pad) :=
  mix (setScales p v).mixer (fun _ => 0) (unitVec i)

def On (is : List Pad) (r : Pads F) := ∀ i, i ∉ is → r i = 0

def Handles (p : Public Data F) (v : Scales F) (is : List Pad) (qs : List (Q F)) :=
  ∀ z : Z F, ∃ r : Pads F, On is r ∧
    ∀ q ∈ qs, matrix (setScales p v) r q = dot z q.row

def active (is : List Pad) (i : Pad) := decide (i ∈ is)

def correction (p : Public Data F) (v : Scales F) (is : List Pad) (qs : List (Q F))
    (z : Z F) := mask (active is) (solve (setScales p v) (active is) qs z)

def gap (p : Public Data F) (v : Scales F) (is : List Pad) (qs : List (Q F))
    (q : Q F) (z : Z F) :=
  dot z q.row + matrix (setScales p v) (correction p v is qs z) q

def Lin (f : Z F → F) := ∀ (k : F) x y, f (axpy k x y) = k * f x + f y

omit [IsCharP F 2] in
theorem gapLin (p : Public Data F) (v : Scales F) (is : List Pad) (qs : List (Q F))
    (q : Q F) : Lin (gap p v is qs q) := by
  intro k x y
  let a := setScales p v
  let b := active is
  have h := congrFun (evalLin a b k (solve a b qs x) (solve a b qs y)) q
  unfold gap correction
  rw [dotAdd,solveLin]
  simp only [eval,a,b,axpy] at h
  rw [h]; grind

theorem corrected (p : Public Data F) (v : Scales F) (is : List Pad) (qs : List (Q F))
    (h : Handles p v is qs) (z : Z F) :
    On is (correction p v is qs z) ∧ ∀ t ∈ qs,
      matrix (setScales p v) (correction p v is qs z) t = dot z t.row := by
  obtain ⟨r,hr,ok⟩ := h z
  have eq : mask (active is) r = r := by
    funext i; by_cases e : i ∈ is <;> simp [mask,active,e]; exact (hr i e).symm
  constructor
  · intro i hi; simp [correction,mask,active,hi]
  · apply recover (setScales p v) (active is) qs z r
    unfold Matches eval; rw [eq]; exact ok

omit [DecidableEq F] in
theorem unaffected (p : Public Data F) (v w : Scales F) (is : List Pad)
    (i : Pad) (fresh : i ∉ is) (r : Pads F) (hr : On is r) (q : Q F) :
    matrix (setScales p (splice p i w v)) r q = matrix (setScales p v) r q := by
  have a := changeColumn p allPads i v w r q
  rw [useAll,useAll,hr i fresh] at a; grind

omit [IsCharP F 2] [DecidableEq F] in
theorem columnSplice (p : Public Data F) (v w : Scales F) (i : Pad) :
    column p (splice p i w v) i = column p w i := by
  funext j
  cases j with
  | inl => rfl
  | inr j =>
    by_cases e : p.mixer.anchor j = i
    · simp [column,mix,setScales,splice,e]
    · simp [column,mix,setScales,splice,e,unitVec,Ne.symm e] <;> grind

theorem insertFresh (p : Public Data F) (v w : Scales F) (is : List Pad)
    (qs : List (Q F)) (q : Q F) (h : Handles p v is qs) (i : Pad)
    (fresh : i ∉ is ∨ w = v)
    (nz : gap p v is qs q (column p w i) ≠ 0) :
    Handles p (splice p i w v) (i::is) (q::qs) := by
  let a := column p w i
  let b := correction p v is qs
  let P := setScales p (splice p i w v)
  let r := axpy 1 (unitVec i) (b a)
  have mb (x : Z F) (t : Q F) : matrix P (b x) t = matrix (setScales p v) (b x) t := by
    rcases fresh with ne | eq
    · exact unaffected p v w is i ne _ (corrected p v is qs h x).1 t
    · have e : splice p i w v = v := by funext j; simp [splice,eq]
      unfold P; rw [e]
  have mr (t : Q F) : matrix P r t = gap p v is qs t a := by
    have e : matrix P (unitVec i) t = dot a t.row :=
      congrArg (fun z => dot z t.row) (columnSplice p v w i)
    unfold r; rw [matrixLinear P 1]; simp only [axpy,e,mb]
    change 1 * dot a t.row + matrix (setScales p v) (b a) t = _
    unfold gap; dsimp only [b]; grind
  intro z
  let k := gap p v is qs q z * (gap p v is qs q a)⁻¹
  refine ⟨axpy k r (b z),?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,_root_.not_or] at hj
    have ha := (corrected p v is qs h a).1 j hj.2
    have hz := (corrected p v is qs h z).1 j hj.2
    simp only [axpy,r,b,unitVec,ite_eq_right (Ne.symm hj.1),ha,hz]; grind
  · intro t ht
    rw [matrixLinear P k]; simp only [axpy,mr,mb]
    rcases List.mem_cons.mp ht with he | mem
    · subst t
      have inv := Field.inv_mul_cancel nz
      have eq : k * gap p v is qs q a = gap p v is qs q z := by
        unfold k a; grind
      rw [eq]; unfold gap; dsimp only [b]; grind
    · have ha := (corrected p v is qs h a).2 t mem
      have hz := (corrected p v is qs h z).2 t mem
      simp only [gap,b,ha,hz]; grind

omit [IsCharP F 2] in
theorem solveSilent (p : Public Data F) (use : Pad → Bool) (qs : List (Q F)) (z : Z F)
    (hz : Silent qs z) : solve p use qs z = fun _ => 0 := by
  generalize hn : qs.length = n
  induction n generalizing qs with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero hn
    rw [h,solve]
  | succ n ih =>
    cases qs with
    | nil => simp at hn
    | cons q qs =>
      rw [solve]
      split
      next => exact ih qs (fun t ht => hz t (by simp [ht])) (by simpa using hn)
      next i _ =>
        have hq := hz q (by simp)
        have hs : Silent (qs.map (reduce p use q i)) z := by
          intro t ht
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
          simp only [reduce,combine,linRow,hq,hz a (by simp [ha])]; grind
        have e : eval p use (fun _ => 0) q = 0 := by
          have u := congrFun (evalLin p use 1 (fun _ => 0) (fun _ => 0)) q
          rw [show axpy (1:F) (fun _ : Pad => 0) (fun _ => 0) = (fun _ => 0)
            by funext j; unfold axpy; grind] at u
          simp only [axpy] at u; grind
        rw [ih _ hs (by simpa using hn)]
        funext j; simp only [axpy,hq,e]; grind

omit [IsCharP F 2] in
theorem gapSilent (p : Public Data F) (v : Scales F) (is : List Pad) (qs : List (Q F))
    (q : Q F) (z : Z F) (hz : Silent qs z) : gap p v is qs q z = dot z q.row := by
  let a := setScales p v
  let b := active is
  have e := congrFun (evalLin a b 1 (fun _ => 0) (fun _ => 0)) q
  rw [show axpy (1:F) (fun _ : Pad => 0) (fun _ => 0) = (fun _ => 0)
    by funext j; unfold axpy; grind] at e
  simp only [axpy,eval,a,b] at e
  unfold gap correction
  rw [solveSilent _ _ qs z hz]; grind

#print axioms insertFresh
#print axioms gapSilent

end Layer.Direct.Witness
