/-
  W375 wide compact opening. Lean 4.36, Std only. From docs/hinoki:
    export LEAN_PATH=$(mktemp -d)
    for f in W375Layer W375Joint W375Ring W375Coverage; do
      lean -DwarningAsError=true -o "$LEAN_PATH/$f.olean" "$f.lean" || exit 1
    done

  The final message has 256 coordinates after two groups of four binary
  folds. Prove a bound over the actual lane rules for *every* permitted
  mixer. For the remaining disclosures keep one simultaneous correction
  preserving all final coordinates except a public pivot.

  visitLegal covers arbitrary u64 draws and accepted scales. finalLoss
  bounds a single part of the simulated bad-path count, conditional on
  the fold prediction bound. It does not model BLAKE3 as uniform. The
  jointCoverage theorem requires separate residual and pivot certificates
  for the realized disclosures. Neither their existence nor their frequency
  follows from the final-message bound. This is a sufficient condition,
  so failure to supply these certificates does not imply a privacy failure.
-/
import W375Ring
open Lean.Grind
namespace Layer.Coverage
open Joint
set_option maxHeartbeats 1200000
variable {I J F : Type} [Field F] [IsCharP F 2]

-- Eliminate one input coordinate per independently prescribable output.
-- Inputs vanish outside support. No assumption about the size of F.
theorem capacity (m : (I → F) → J → F) (lin : LinearMap m)
    (qs : List J) (distinct : qs.Nodup) (support : List I)
    (onto : ∀ y : J → F, ∃ v, (∀ i, i ∉ support → v i = 0) ∧ ∀ j ∈ qs, m v j = y j) :
    qs.length ≤ support.length := by
  classical
  induction qs generalizing support with
  | nil => simp
  | cons j qs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    obtain ⟨u,supp,hit⟩ := onto (fun k => if k=j then 1 else 0)
    have nonzero : ∃ i, u i ≠ 0 := by
      apply Classical.byContradiction; intro hn
      have h (i) : u i = 0 := Classical.byContradiction (fun ne => hn ⟨i,ne⟩)
      have eq : axpy 1 u u = u := by funext i; simp only [axpy,h]; grind
      have one := hit j (by simp)
      simp only [ite_true] at one
      have e := congrFun (lin 1 u u) j
      rw [eq] at e; unfold axpy at e; grind
    obtain ⟨i,nz⟩ := nonzero
    have mem : i ∈ support := Classical.byContradiction (fun n => nz (supp i n))
    have bound : qs.length ≤ (support.erase i).length := by
      apply ih nd
      intro y
      obtain ⟨v,s,h⟩ := onto y
      refine ⟨axpy (v i * (u i)⁻¹) u v,?_,?_⟩
      · intro a ha
        unfold axpy
        by_cases ai : a = i
        · subst a; have := Field.inv_mul_cancel nz; grind
        have out : a ∉ support := fun e => ha ((List.mem_erase_of_ne ai).mpr e)
        rw [supp a out,s a out]; grind
      · intro k hk
        have ne : k ≠ j := by intro e; subst k; exact fresh hk
        have zero := hit k (List.mem_cons_of_mem j hk)
        simp only [ite_eq_right ne] at zero
        rw [lin]; unfold axpy; rw [zero,h k (List.mem_cons_of_mem j hk)]; grind
    rw [List.length_erase_of_mem mem] at bound
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]; omega

abbrev MapTo (I F : Type) := Pads F → I → F
def Full (a : MapTo I F) := ∀ y : I → F, ∃ r, a r = y
def pencil (a b : MapTo I F) (x : F) : MapTo I F := fun r => axpy x (b r) (a r)

omit [IsCharP F 2] in
theorem pencilLin {a b : MapTo I F} (ha : LinearMap a) (hb : LinearMap b) (x : F) :
    LinearMap (pencil a b x) := by
  intro k r s; unfold pencil; rw [ha,hb]; funext i; unfold axpy; grind

-- A missing output gives a nonzero functional vanishing on the image.
theorem missing (is : List I) (all : ∀ i, i ∈ is) (a : MapTo I F)
    (lin : LinearMap a) (bad : ¬Full a) :
    ∃ L : (I → F) → F, (∀ k u v, L (axpy k u v) = k*L u + L v) ∧
      (∀ r, L (a r) = 0) ∧ ∃ y, L y ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  apply bad
  intro y
  have ok : Compatible is a y := by
    intro L _ h z
    exact Classical.byContradiction (fun n => hn ⟨L,h,z,y,n⟩)
  obtain ⟨r,e⟩ := (imageCriterion is a lin y).2 ok
  exact ⟨r,funext fun i => e i (all i)⟩

-- Distinct exceptional challenges have independent annihilators. Applying
-- the pencil at x kills the x coordinate and scales every other coordinate
-- by a nonzero factor. This avoids a determinant over the 2,048 columns.
theorem exceptional (a b : MapTo I F) (base : Full a) (xs : List F) (nd : xs.Nodup)
    (L : F → (I → F) → F)
    (lin : ∀ x k u v, L x (axpy k u v) = k*L x u + L x v)
    (kill : ∀ x ∈ xs, ∀ r, L x (pencil a b x r) = 0)
    (nz : ∀ x ∈ xs, ∃ y, L x y ≠ 0) :
    ∀ y : F → F, ∃ v, ∀ x ∈ xs, L x v = y x := by
  induction xs with
  | nil => exact fun _ => ⟨fun _ => 0,by simp⟩
  | cons x xs ih =>
    obtain ⟨fresh,dist⟩ := List.nodup_cons.mp nd
    intro y
    obtain ⟨u,hu⟩ := nz x (by simp)
    let c := y x * (L x u)⁻¹
    let z := fun t => (y t + c * L t u) * t * (x+t)⁻¹
    obtain ⟨v,hv⟩ := ih dist (fun t ht => kill t (by simp [ht]))
      (fun t ht => nz t (by simp [ht])) z
    obtain ⟨r,hr⟩ := base v
    refine ⟨axpy c u (pencil a b x r),?_⟩
    intro t ht
    rw [lin]
    rcases List.mem_cons.mp ht with e|e
    · subst t; rw [kill x (by simp)]; have := Field.inv_mul_cancel hu; unfold c; grind
    have tx : x+t ≠ 0 := by
      intro eq
      have : x = t := by grind
      exact fresh (this.symm ▸ e)
    have ne : t ≠ 0 := by
      intro eq
      obtain ⟨w,hw⟩ := nz t ht
      obtain ⟨s,hs⟩ := base w
      have eqn := kill t ht s
      rw [pencil,lin,hs] at eqn; grind
    have kt := kill t ht r
    rw [pencil,lin,hr,hv t e] at kt
    rw [pencil,lin,hr,hv t e]
    have := Field.inv_mul_cancel ne
    have := Field.inv_mul_cancel tx
    unfold z at *; grind

theorem pencilBound (is : List I) (all : ∀ i, i ∈ is) (a b : MapTo I F)
    (ha : LinearMap a) (hb : LinearMap b) (base : Full a) (xs : List F)
    (nd : xs.Nodup) (bad : ∀ x ∈ xs, ¬Full (pencil a b x)) : xs.length ≤ is.length := by
  classical
  have ex (x : F) : ∃ l : (I → F) → F,
      (∀ k u v, l (axpy k u v) = k*l u + l v) ∧
      (x ∈ xs → (∀ r, l (pencil a b x r) = 0) ∧ ∃ y, l y ≠ 0) := by
    by_cases h : x ∈ xs
    · obtain ⟨l,ll,p⟩ := missing is all _ (pencilLin ha hb x) (bad x h)
      exact ⟨l,ll,fun _ => p⟩
    · exact ⟨fun _ => 0,by intros; grind,by simp [h]⟩
  let L x := Classical.choose (ex x)
  have spec x := Classical.choose_spec (ex x)
  have h := exceptional a b base xs nd L (fun x => (spec x).1)
    (fun x hx => ((spec x).2 hx).1) (fun x hx => ((spec x).2 hx).2)
  apply capacity (fun v x => L x v) _ xs nd is
  · intro y; obtain ⟨v,p⟩ := h y; exact ⟨v,fun i hn => (hn (all i)).elim,p⟩
  · intro k u v; funext x; exact (spec x).1 k u v

-- W375 2x2 wide fixture. 65,536 slots, 63,283 active, first data slot
-- 2,253. Mixing starts at 2,048 and includes the 205 filler slots.
abbrev Block := Fin 256
abbrev Lane := Fin 256
abbrev Data := Fin 248 × Lane
abbrev Pad := Fin 2048

theorem geometry : (65536 - 63283) / 256 = 8 ∧
    (65536 - 63283) % 256 = 205 ∧ 8 * 256 = 2048 ∧ (8 + 248) * 256 = 65536 := by
  decide

-- Exactly the support properties used from compact_mask::Layout::visit.
-- No distributional assumption on swaps, scale retries or between lanes.
structure Legal (m : Mixer Data F) : Prop where
  outside : ∀ j l, (m.anchor (j,l)).val % 256 ≠ l.val
  distinct : ∀ l i j, m.anchor (i,l) = m.anchor (j,l) → i = j
  unit : ∀ d, m.scale d ≠ 0

-- Enumerate the 2,040 eligible pads in ascending order. Each run of
-- 256 anchors omits exactly the current lane. A draw indexes the
-- remaining suffix using u64 remainder, as in compact_mask::visit.
abbrev Index := Fin 2040
def eligible (l : Lane) (i : Index) : Pad :=
  let k := i.val%255
  ⟨(i.val/255)*256 + if k < l.val then k else k+1, by unfold k; split <;> omega⟩

theorem outsideLane (l : Lane) (i : Index) : (eligible l i).val % 256 ≠ l.val := by
  simp only [eligible]; split <;> omega

theorem eligibleInj (l : Lane) (i j : Index) (e : eligible l i = eligible l j) : i = j := by
  have h := congrArg Fin.val e
  simp only [eligible] at h
  apply Fin.ext; split at h <;> split at h <;> omega

def swap (i j k : Index) := if k = i then j else if k = j then i else k

theorem swapTwice (i j k : Index) : swap i j (swap i j k) = k := by
  unfold swap; split <;> split <;> grind

def chosen (raw : Nat → UInt64) (i : Index) : Index :=
  ⟨i.val + (raw i.val).toNat % (2040-i.val),by
    have := Nat.mod_lt (raw i.val).toNat (show 0 < 2040-i.val by omega); omega⟩

-- Reindexing backwards gives the initial address at a shuffled slot.
def shuffled (raw : Nat → UInt64) : Nat → Index → Index
  | 0, k => k
  | n+1, k =>
    if h : n < 2040 then
      let i : Index := ⟨n,h⟩
      shuffled raw n (swap i (chosen raw i) k)
    else shuffled raw n k

theorem shuffledInj (raw : Nat → UInt64) (n : Nat) (i j : Index)
    (e : shuffled raw n i = shuffled raw n j) : i = j := by
  induction n generalizing i j with
  | zero => exact e
  | succ n ih =>
    simp only [shuffled] at e
    split at e
    next h =>
      let a : Index := ⟨n,h⟩
      have he := congrArg (swap a (chosen raw a)) (ih _ _ e)
      simpa only [a,swapTwice] using he
    next => exact ih _ _ e

-- Later swaps cannot change a position already emitted by the visitor.
theorem stable (raw : Nat → UInt64) (i : Index) (n : Nat) (h : i.val < n) :
    shuffled raw n i = shuffled raw (i.val+1) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i.val = n
    · rw [e]
    rw [shuffled]
    split
    next hn =>
      let a : Index := ⟨n,hn⟩
      have hi : i ≠ a := by intro same; exact e (congrArg Fin.val same)
      have hj : i ≠ chosen raw a := by
        intro same
        have eq := congrArg Fin.val same
        simp only [chosen,a] at eq; omega
      have step : swap a (chosen raw a) i = i := by simp [swap,hi,hj]
      change shuffled raw n (swap a (chosen raw a) i) = _
      rw [step]; exact ih (by omega)
    next => exact ih (by omega)

def visit (raw : Lane → Nat → UInt64) (scales : Data → F) : Mixer Data F :=
  ⟨fun (i,l) => eligible l (shuffled (raw l) (i.val+1) ⟨i.val,by omega⟩),scales⟩

omit [IsCharP F 2] in
theorem visitLegal (raw : Lane → Nat → UInt64) (scales : Data → F)
    (accepted : ∀ d, scales d ≠ 0) : Legal (visit raw scales) := by
  refine ⟨fun j l => outsideLane l _,?_,accepted⟩
  intro l i j e
  let a : Index := ⟨i.val,by omega⟩
  let b : Index := ⟨j.val,by omega⟩
  have same : shuffled (raw l) 248 a = shuffled (raw l) 248 b := by
    rw [stable _ a 248 i.isLt,stable _ b 248 j.isLt]
    exact eligibleInj l _ _ e
  have v := congrArg Fin.val (shuffledInj _ _ _ _ same)
  exact Fin.ext v

def loc (i : Block) (l : Lane) : Addr Data :=
  if h : i.val < 8 then .inl ⟨i.val*256 + l.val,by omega⟩
  else .inr (⟨i.val-8,by omega⟩,l)

def pick (m : Mixer Data F) : Addr Data → Pad
  | .inl j => j
  | .inr d => m.anchor d

def coeff (m : Mixer Data F) : Addr Data → F
  | .inl _ => 1
  | .inr d => m.scale d

omit [IsCharP F 2] in
theorem separate {m : Mixer Data F} (ok : Legal m) (l : Lane) (i j : Block)
    (eq : pick m (loc i l) = pick m (loc j l)) : i = j := by
  apply Fin.ext
  unfold loc at eq
  split at eq <;> split at eq <;> simp only [pick] at eq
  · have ev := congrArg Fin.val eq; dsimp only at ev; omega
  · have n := ok.outside ⟨j.val-8,by omega⟩ l
    have ev := congrArg Fin.val eq; dsimp only at ev; omega
  · have n := ok.outside ⟨i.val-8,by omega⟩ l
    have ev := congrArg Fin.val eq; dsimp only at ev; omega
  · have ev := congrArg Fin.val (ok.distinct l _ _ eq); dsimp only at ev; omega

-- Each group of 256 consecutive slots supplies one final message word.
-- A state is indexed by the lane still to be folded. Interpolate the
-- low bit first, consistently with bind_low and equality_table.
abbrev State (F : Type) := Nat → MapTo Block F

def initial (m : Mixer Data F) : State F :=
  fun k r i => mix m (fun _ => 0) r (loc i ⟨k%256,by omega⟩)

omit [IsCharP F 2] in
theorem initialFull {m : Mixer Data F} (ok : Legal m) (k : Nat) : Full (initial m k) := by
  classical
  let l : Lane := ⟨k%256,by omega⟩
  let pos i := pick m (loc i l)
  intro y
  let r (p : Pad) := if h : ∃ i, pos i = p then
      (coeff m (loc h.choose l))⁻¹ * y h.choose else 0
  refine ⟨r,?_⟩
  funext i
  have e : initial m k r i = coeff m (loc i l) * r (pos i) := by
    change mix m (fun _ => 0) r (loc i l) = coeff m (loc i l) * r (pick m (loc i l))
    cases loc i l <;> simp only [mix,coeff,pick] <;> grind
  have nz : coeff m (loc i l) ≠ 0 := by
    cases loc i l with
    | inl j => simp only [coeff]; grind
    | inr d => exact ok.unit d
  have mem : ∃ j, pos j = pos i := ⟨i,rfl⟩
  rw [e]
  unfold r
  rw [dite_eq_left mem,separate ok l _ _ mem.choose_spec]
  exact offsetChoice _ _ nz

omit [IsCharP F 2] in
theorem initialLin (m : Mixer Data F) (k : Nat) : LinearMap (initial m k) := by
  intro c u v; funext i
  simp only [initial,axpy]
  cases loc i ⟨k%256,by omega⟩ <;> simp only [mix,axpy] <;> grind

def diff (s : State F) (k : Nat) : MapTo Block F :=
  fun r i => s (2*k+1) r i + s (2*k) r i

def bind (s : State F) (x : F) : State F := fun k => pencil (s (2*k)) (diff s k) x

omit [IsCharP F 2] in
theorem diffLin {s : State F} (lin : ∀ k, LinearMap (s k)) (k : Nat) :
    LinearMap (diff s k) := by
  intro c u v; funext i; unfold diff; rw [lin _,lin _]; unfold axpy; grind

def stage (m : Mixer Data F) (xs : List F) : State F := xs.foldl bind (initial m)

omit [IsCharP F 2] in
theorem stageLin (m : Mixer Data F) (xs : List F) (k : Nat) :
    LinearMap (stage m xs k) := by
  suffices h : ∀ s : State F, (∀ j, LinearMap (s j)) → ∀ j, LinearMap (xs.foldl bind s j) from
    h _ (initialLin m) k
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro s lin
    exact ih (bind s x) (fun j => pencilLin (lin _) (diffLin lin j) x)

-- Alphabet is the set of field elements, not a distribution. The proof
-- counts distinct values, never distinct XOF bytes or grinding attempts.
structure Alphabet (F : Type) where
  elems : List F
  nd : elems.Nodup
  all : ∀ x, x ∈ elems

noncomputable def exceptions (a : Alphabet F) (m : Mixer Data F) (pre : List F) : List F := by
  classical
  exact if Full (stage m pre 0) then
    a.elems.filter fun x => decide (¬Full (stage m (pre ++ [x]) 0))
    else []

theorem exceptionCount (a : Alphabet F) (m : Mixer Data F) (pre : List F) :
    (exceptions a m pre).length ≤ 256 := by
  classical
  unfold exceptions
  split
  next base =>
    have h := pencilBound (List.finRange 256) List.mem_finRange (stage m pre 0)
      (diff (stage m pre) 0) (stageLin _ _ _) (diffLin (stageLin _ _) _) base
      (a.elems.filter fun x => decide (¬Full (stage m (pre ++ [x]) 0)))
      (List.Nodup.sublist List.filter_sublist a.nd) (by
        intro x hx
        have e := _root_.of_decide_eq_true (List.mem_filter.mp hx).2
        simp only [stage,List.foldl_append,List.foldl_cons,List.foldl_nil] at e
        exact e)
    simp only [List.length_finRange] at h
    exact h
  next => simp

-- A path contains the realized mixer and all eight fold challenges, in
-- order. Its multiplicity may depend on everything in the experiment.
structure Sample (F : Type) where
  mixer : Mixer Data F
  draws : List F

def history (p : Sample F) (i : Nat) := p.draws.take i
def draw (p : Sample F) (i : Nat) := p.draws[i]?.getD 0

omit [IsCharP F 2] in
theorem firstLoss (a : Alphabet F) (p : Sample F) (ok : Legal p.mixer) (n : Nat)
    (len : n ≤ p.draws.length) (bad : ¬Full (stage p.mixer (history p n) 0)) :
    ∃ i < n, draw p i ∈ exceptions a p.mixer (history p i) := by
  classical
  induction n with
  | zero =>
    simp only [history,List.take_zero,stage,List.foldl_nil] at bad
    exact (bad (initialFull ok 0)).elim
  | succ n ih =>
    by_cases base : Full (stage p.mixer (history p n) 0)
    · refine ⟨n,by omega,?_⟩
      rw [exceptions,ite_eq_left base,List.mem_filter]
      refine ⟨a.all _,_root_.decide_eq_true ?_⟩
      have t : history p (n+1) = history p n ++ [draw p n] := by
        have h : n < p.draws.length := by omega
        simp only [history,draw,List.getElem?_eq_getElem h,Option.getD_some]
        exact List.take_succ_eq_append_getElem h
      rw [← t]; exact bad
    · obtain ⟨i,hi,h⟩ := ih (by omega) base
      exact ⟨i,by omega,h⟩

-- Upper bound on the number of correct single guesses given the mixer
-- and previous folds. The samples need not be independent or uniform.
open scoped Classical in
noncomputable def count {X : Type} (ps : List X) (P : X → Prop) :=
  (ps.filter fun p => decide (P p)).length

def GuessBound (paths : List (Sample F)) (cap : Nat) :=
  ∀ i < 8, ∀ f : Mixer Data F → List F → F,
    count paths (fun p => draw p i = f p.mixer (history p i)) ≤ cap

open scoped Classical in
theorem union {X : Type} (paths : List X) (bad : X → Prop)
    (hit : Nat → X → Prop) (n cap : Nat)
    (cover : ∀ p ∈ paths, bad p → ∃ i < n, hit i p)
    (mass : ∀ i < n, count paths (fun p => hit i p) ≤ cap) :
    count paths (fun p => bad p) ≤ n * cap := by
  classical
  induction n generalizing bad with
  | zero =>
    have h : paths.filter (fun p => decide (bad p)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨m,e⟩ := List.mem_filter.mp hx
      obtain ⟨i,hi,_⟩ := cover x m (_root_.of_decide_eq_true e)
      omega
    unfold count; rw [h]; simp
  | succ n ih =>
    have prev := ih (fun p => bad p ∧ ¬hit n p) (by
      intro p mem fail
      obtain ⟨i,h,e⟩ := cover p mem fail.1
      refine ⟨i,?_,e⟩
      by_cases hi : i = n
      · subst i; exact (fail.2 e).elim
      · omega) (fun i h => mass i (by omega))
    have split (ps : List X) :
        count ps (fun p => bad p) ≤
        count ps (fun p => bad p ∧ ¬hit n p) +
        count ps (fun p => hit n p) := by
      induction ps with
      | nil => simp [count]
      | cons p ps step =>
        by_cases b : bad p <;> by_cases h : hit n p <;> simp [count,b,h] at step ⊢ <;> omega
    rw [Nat.succ_mul]
    exact Nat.le_trans (split paths) (Nat.add_le_add prev (mass n (by omega)))

open scoped Classical in
theorem finalLoss (a : Alphabet F) (paths : List (Sample F)) (cap : Nat)
    (valid : ∀ p ∈ paths, Legal p.mixer ∧ p.draws.length = 8)
    (budget : GuessBound paths cap) :
    count paths (fun p => ¬Full (stage p.mixer p.draws 0)) ≤ 2048 * cap := by
  classical
  let event (i : Nat) (p : Sample F) := draw p i ∈ exceptions a p.mixer (history p i)
  rw [show 2048 * cap = 8 * (256 * cap) by omega]
  apply union paths _ event 8 (256*cap)
  · intro p hp bad
    obtain ⟨ok,n⟩ := valid p hp
    apply firstLoss a p ok 8 (by omega)
    simpa [history,← n] using bad
  · intro i hi
    let guess (j : Nat) (m : Mixer Data F) (xs : List F) :=
      (exceptions a m xs)[j]?.getD 0
    apply union paths (event i) (fun j p => draw p i = guess j p.mixer (history p i)) 256 cap
    · intro p _ hit
      obtain ⟨j,hj,e⟩ := List.getElem_of_mem hit
      refine ⟨j,Nat.lt_of_lt_of_le hj (exceptionCount _ _ _),?_⟩
      simp only [guess,List.getElem?_eq_getElem hj,Option.getD_some,e]
    · exact fun j _ => budget i hi (guess j)

-- For a fresh uniform draw at each step a single guess hits at most
-- 1/2^128 of tapes. This is a benchmark for the probability term, not a
-- theorem about BLAKE3. Conditioning on completed proofs needs justification
-- (in particular the prover aborts at a zero first fold challenge).
theorem uniformExample (a : Alphabet F) (paths : List (Sample F)) (cap : Nat)
    (valid : ∀ p ∈ paths, Legal p.mixer ∧ p.draws.length = 8)
    (budget : GuessBound paths cap) (fresh : 2^128 * cap ≤ paths.length) :
    2^117 * count paths (fun p => ¬Full (stage p.mixer p.draws 0)) ≤ paths.length := by
  have e := Nat.mul_le_mul_left (2^117) (finalLoss a paths cap valid budget)
  rw [← Nat.mul_assoc,show 2^117 * 2048 = (2:Nat)^128 by decide] at e
  exact Nat.le_trans e fresh

-- Actual final-message rows as sparse lists over compact anchors and
-- mixed slots. advance follows bind_low. Repeated addresses add.
def mulRow (c : F) (r : Row Data F) : Row Data F :=
  r.map fun (i,w) => (i,c*w)

omit [IsCharP F 2] in
theorem linRow (z : Addr Data → F) (a b : Row Data F) (c : F) :
    dot z (mulRow c a ++ b) = c * dot z a + dot z b := by
  induction a with
  | nil => simp only [mulRow,List.map_nil,List.nil_append,dot]; grind
  | cons t a ih =>
    cases t; simp only [mulRow,List.map_cons,List.cons_append,dot] at *
    rw [ih]; grind

abbrev Table (F : Type) := Nat → Block → Row Data F

def startRows : Table F := fun k i => [(loc i ⟨k%256,by omega⟩,1)]
def advance (s : Table F) (x : F) : Table F := fun k i =>
  let lo := s (2*k) i
  mulRow x (s (2*k+1) i ++ lo) ++ lo

def endRow (xs : List F) : Block → Row Data F := xs.foldl advance startRows 0

omit [IsCharP F 2] in
theorem endRowEq (m : Mixer Data F) (xs : List F) (r : Pads F) (i : Block) :
    noise m r (endRow xs i) = stage m xs 0 r i := by
  have append (a b : Row Data F) : noise m r (a ++ b) = noise m r a + noise m r b := by
    unfold noise
    induction a with
    | nil => simp only [List.nil_append,dot]; grind
    | cons t a ih => cases t; simp only [List.cons_append,dot,ih]; grind
  suffices h : ∀ (t : Table F) (s : State F),
      (∀ k, noise m r (t k i) = s k r i) →
      ∀ k, noise m r (xs.foldl advance t k i) = xs.foldl bind s k r i by
    apply h startRows (initial m) _ 0
    intro k; simp only [noise,startRows,dot,initial]; grind
  induction xs with
  | nil => exact fun _ _ h => h
  | cons x xs ih =>
    intro t s eq
    apply ih (advance t x) (bind s x)
    intro k
    have e := append (t (2*k+1) i) (t (2*k) i)
    rw [eq,eq] at e
    have lo := eq (2*k)
    unfold noise at *
    simp only [advance,linRow,e,lo,bind,pencil,axpy,diff]

-- Two pins, four folds per level, switch pins, and both sets of queries.
-- Wide 7-8~14-10 with 22 query work bits sends 16 lanes at level one
-- and omits one of 16 at level two. This is a count, not a rank claim.
def otherCount := 2 + 4*(2*6+2) + 31*16 + 2 + 4*(2*5+2) + 27*15
theorem rowCounts : otherCount = 1009 ∧ otherCount + 256 = 1265 := by decide

abbrev Q (F : Type) := Query Data F

-- A public path certificate. Each nonfinal row has a correction producing
-- one unit there, zero at all other nonfinal rows and zero on every final
-- block except the pivot. All use the SAME mixer and fold challenges.
-- The pivot itself is then forced by the public dot-product equation.
def Residual (p : Public Data F) (xs : List F) (pivot : Block) (other : List (Q F)) :=
  ∀ a ∈ other, ∃ u : Pads F,
    (∀ j, j ≠ pivot → stage p.mixer xs 0 u j = 0) ∧
    matrix p u a = 1 ∧ ∀ b ∈ other, b ≠ a → matrix p u b = 0

theorem adjust (p : Public Data F) (xs : List F) (pivot : Block) (other : List (Q F))
    (cert : Residual p xs pivot other) (y : Q F → F) (r : Pads F) :
    ∃ s, (∀ j, j ≠ pivot → stage p.mixer xs 0 s j = stage p.mixer xs 0 r j) ∧
      ∀ b ∈ other, matrix p s b = y b := by
  induction other with
  | nil => exact ⟨r,fun _ _ => rfl,by simp⟩
  | cons a qs ih =>
    have sub : Residual p xs pivot qs := by
      intro b mem
      obtain ⟨u,z,o,h⟩ := cert b (by simp [mem])
      exact ⟨u,z,o,fun c hc => h c (by simp [hc])⟩
    obtain ⟨s,same,done⟩ := ih sub
    obtain ⟨u,z,o,h⟩ := cert a (by simp)
    refine ⟨axpy (y a + matrix p s a) u s,?_,?_⟩
    · intro j hj
      rw [stageLin _ _ _]; unfold axpy; rw [z j hj,same j hj]; grind
    · intro b hb
      rw [matrixLinear p]; unfold axpy
      by_cases e : b = a
      · subst b; rw [o]; grind
      · rw [h b hb e,done b ((List.mem_cons.mp hb).resolve_left e)]; grind

def free (xs : List F) (o : Block → F) (k : Block) (prior : List (Q F)) :=
  ((List.finRange 256).erase k).map (fun j => Query.mk (endRow xs j) (o j)) ++ prior

theorem freeCoverage (p : Public Data F) (xs : List F) (o : Block → F) (k : Block)
    (prior : List (Q F)) (full : Full (stage p.mixer xs 0))
    (cert : Residual p xs k prior) (y : Q F → F) :
    ∃ r, ∀ q ∈ free xs o k prior, matrix p r q = y q := by
  obtain ⟨r,hit⟩ := full (fun j => y ⟨endRow xs j,o j⟩)
  obtain ⟨s,preserved,solved⟩ := adjust p xs k prior cert y r
  refine ⟨s,?_⟩
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have ne : j ≠ k := by
      intro e
      subst j
      exact (List.Nodup.not_mem_erase (List.nodup_finRange _)) hj
    change noise p.mixer s (endRow xs j) = _
    rw [endRowEq,preserved j ne,hit]
  · exact solved q h

-- rhs and the offsets refer to the frozen BEEP batch and fold equations.
-- A nonzero pivot and the residual certificates still have to be supplied
-- for the actual public transcript. No rank follows from rowCounts alone.
variable [DecidableEq F]
open Transport in
theorem jointCoverage {b : Basis F} {p : Public Data F} {w : Secret Data F}
    {v : View Data F} {path : Path Data F} {h : Clear F} {A B : F}
    (law : ∀ x, b.tr x = partialTrace x 128) (inputs : Inputs b p w v path h A B)
    (xs : List F) (o : Block → F) (k : Block) (prior : List (Q F))
    (full : Full (stage p.mixer xs 0)) (cert : Residual p xs k prior)
    (a c : F) (nz : a ≠ 0) (rhs : (Q F → F) → F) (use : Uses (free xs o k prior) rhs)
    (all : ∀ i ∈ responses p v, i = ⟨endRow xs k,o k⟩ ∨ i ∈ free xs o k prior)
    (eqn : ∀ (x : Data → F) (r : Pads F),
      let y := fun q : Q F => dot (mix p.mixer x r) q.row
      a*y ⟨endRow xs k,o k⟩ = c*plain x (opening b p v path).weights + rhs y)
    (offset : o k = a⁻¹*(c*(opening b p v path).target + rhs Query.offset)) :
    Good p w v :=
  finalCoordinate p w v _ (Transport.transport law inputs).2.1 (free xs o k prior)
    ⟨endRow xs k,o k⟩ a c nz all (freeCoverage p xs o k prior full cert) rhs use eqn offset

#print axioms visitLegal
#print axioms uniformExample
#print axioms initialFull
#print axioms finalLoss
#print axioms jointCoverage

end Layer.Coverage
