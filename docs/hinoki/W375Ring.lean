/-
  W375 field claim from the extra product layer to the compact BEEP input.
  Lean 4.36.0, Std only. From docs/hinoki:
    out=$(mktemp -d)
    export LEAN_PATH="$out"
    lean -DwarningAsError=true -o "$out/W375Layer.olean" W375Layer.lean
    lean -DwarningAsError=true -o "$out/W375Joint.olean" W375Joint.lean
    lean -DwarningAsError=true W375Ring.lean

  All equalities are for honest, completed paths. Public rows are sparse
  lists. Repeated addresses add, and missing entries have weight zero.
  The interface leaves the old clear claims, unmasked bit sumcheck, field
  basis and concrete memory layout to Hinoki. No Merkle, random oracle,
  row coverage, or Rust refinement theorem is assumed to follow from this.
-/
import W375Joint
open Lean.Grind
namespace Layer.Transport
open Joint
set_option maxHeartbeats 1400000
variable {D F : Type} [Field F]

abbrev Row (D F : Type) := List (D × F)

def scale (a : F) (r : Row D F) : Row D F := r.map fun (i,b) => (i,a*b)

theorem appendDot (z : D → F) (r s : Row D F) :
    plain z (r ++ s) = plain z r + plain z s := by
  induction r with
  | nil => simp only [List.nil_append,plain]; grind
  | cons p r ih => cases p; simp only [List.cons_append,plain,ih]; grind

theorem scaleDot (z : D → F) (a : F) (r : Row D F) :
    plain z (scale a r) = a * plain z r := by
  induction r with
  | nil => simp only [scale,List.map_nil,plain]; grind
  | cons p r ih =>
    cases p
    simp only [scale,List.map_cons,plain] at *
    rw [ih]; grind

-- Each pair of public coefficients has its own two committed pads.
structure Wire (D F : Type) where
  x : F
  c : F
  q : F
  i : D
  j : D

abbrev Wires (D F : Type) := List (Wire D F)
def decode (z : D → F) (w : Wire D F) : Round F :=
  ⟨w.x, w.c + z w.i, w.q + z w.j, z w.i, z w.j⟩

def eval (s : F) (ws : Wires D F) := ws.foldl (fun a w => step a w.c w.q w.x) s

def tailWeight : Wires D F → F
  | [] => 1
  | w::ws => w.x * tailWeight ws

-- pcs/ring_switch::sumcheck_mask_weights, also used here for the affine
-- expression accumulated by binary_sumcheck::masked_circuit.
def pairRow : Wires D F → Row D F
  | [] => []
  | w::ws => (w.i,tailWeight ws)::(w.j,tailWeight ws * (w.x*w.x+w.x))::pairRow ws

def carryRow (r : Row D F) (ws : Wires D F) :=
  scale (tailWeight ws) r ++ pairRow ws

theorem padDot (z : D → F) (ws : Wires D F) (m : F) :
    rounds m padPair (ws.map (decode z)) = tailWeight ws * m + plain z (pairRow ws) := by
  induction ws generalizing m with
  | nil => simp only [rounds,List.map_nil,List.foldl_nil,tailWeight,pairRow,plain]; grind
  | cons w ws ih =>
    change rounds (step m (z w.i) (z w.j) w.x) padPair (ws.map (decode z)) = _
    rw [ih,tailWeight,pairRow,plain,plain]
    unfold step; grind

variable [IsCharP F 2]

theorem announced (z : D → F) (ws : Wires D F) (s : F) :
    rounds s publicPair (ws.map (decode z)) = eval s ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    change rounds (step s (w.c + z w.i + z w.i) (w.q + z w.j + z w.j) w.x)
      publicPair (ws.map (decode z)) = eval (step s w.c w.q w.x) ws
    rw [ih,show w.c + z w.i + z w.i = w.c by grind,show w.q + z w.j + z w.j = w.q by grind]

theorem propagate (z : D → F) (ws : Wires D F) (r : Row D F) (s : F) :
    eval (s + plain z r) ws =
      rounds s clearPair (ws.map (decode z)) + plain z (carryRow r ws) := by
  have h := removeRoundPads (ws.map (decode z)) s (plain z r)
  rw [announced,padDot] at h
  rw [carryRow,appendDot,scaleDot,← h]; grind

-- Public transcript positions of the extra layer, including both triples.
structure Ports (D F : Type) where
  m : D
  a : D
  b : D
  c : D
  aa : D
  bb : D
  cc : D
  ws : Wires D F
  rho : F
  k₀ : F
  k₁ : F
  k₂ : F
  k₃ : F

structure Clear (F : Type) where
  s : F
  u : F
  v : F

def contribution (l : Ports D F) (h : Clear F) :=
  h.s + l.rho*h.u + l.rho*l.rho*h.v

-- The announcement and coefficient list are computed from public data.
-- The first product check carries the entire folded child row.
def extra (l : Ports D F) (msg : Tape F) (t : F) : Claim D F :=
  let S := msg.1[0]?.getD 0
  let X := msg.1[45]?.getD 0
  let Y := msg.1[46]?.getD 0
  let d := msg.2.1
  let e := msg.2.2
  let child := carryRow [(l.m,1)] l.ws
  ⟨[(l.m,1),(l.a,l.rho),(l.b,l.rho*l.rho)] ++
    scale l.k₀ ([(l.a,Y),(l.b,X),(l.c,1)] ++ child) ++
    scale l.k₁ [(l.a,1),(l.aa,t)] ++ scale l.k₂ [(l.b,1),(l.bb,1)] ++
    scale l.k₃ [(l.c,1),(l.cc,t),(l.aa,t*e),(l.bb,d)],
    S + l.rho*X + l.rho*l.rho*Y + l.k₀*(X*Y + eval S l.ws) +
      l.k₁*d + l.k₂*e + l.k₃*(d*e)⟩

variable [DecidableEq F]

def payloadAt (p : Public D F) (w : Secret D F) (v : View D F) :=
  w.payload (words (preimage p w v))

-- The correspondence between logical slots, actual committed words and the
-- clear folded operands is an input. The two products are deterministic.
structure Routed (p : Public D F) (w : Secret D F) (v : View D F)
    (l : Ports D F) (h : Clear F) : Prop where
  valid : v.msg.1.length = 47
  completed : p.tau v.pins v.msg.1 ≠ 0
  stream :
    let pad := (preimage p w v).1
    v.msg.1[0]?.getD 0 = h.s + pad[0]?.getD 0 ∧
    v.msg.1[45]?.getD 0 = h.u + pad[45]?.getD 0 ∧
    v.msg.1[46]?.getD 0 = h.v + pad[46]?.getD 0
  slots :
    let r := preimage p w v
    let z := payloadAt p w v
    let a := r.1[45]?.getD 0
    let b := r.1[46]?.getD 0
    z l.m = r.1[0]?.getD 0 ∧ z l.a = a ∧ z l.b = b ∧ z l.c = a*b ∧
    z l.aa = r.2.1 ∧ z l.bb = r.2.2 ∧ z l.cc = r.2.1*r.2.2
  fold : rounds h.s clearPair (l.ws.map (decode (payloadAt p w v))) = h.u*h.v

theorem extraDot {p : Public D F} {w : Secret D F} {v : View D F}
    {l : Ports D F} {h : Clear F} (wire : Routed p w v l h) :
    let g := extra l v.msg (p.tau v.pins v.msg.1)
    g.target + plain (payloadAt p w v) g.weights = contribution l h := by
  have eq := (recoveredLayer p w v (l.ws.map (decode (payloadAt p w v))) h.s h.u h.v
    l.rho l.k₀ l.k₁ l.k₂ l.k₃ wire.valid wire.completed wire.fold wire.stream).2
  rw [announced,padDot] at eq
  obtain ⟨hm,ha,hb,hc,ha',hb',hc'⟩ := wire.slots
  simp only [extra,carryRow,appendDot,scaleDot,plain,hm,ha,hb,hc,ha',hb',hc',contribution]
  unfold layerChecks check comparePads at eq
  rw [← eq]; grind

section
omit [DecidableEq F]
-- Arithmetic and old binary terms already include their public offsets.
-- Sparse concatenation represents zero extension and componentwise addition.
def batch (a b g : Claim D F) (beta : F) : Claim D F :=
  ⟨a.weights ++ scale beta (b.weights ++ g.weights), a.target + beta*(b.target+g.target)⟩

theorem batchDot (z : D → F) (a b g : Claim D F) (beta A B C : F)
    (ha : a.target + plain z a.weights = A)
    (hb : b.target + plain z b.weights = B)
    (hg : g.target + plain z g.weights = C) :
    (batch a b g beta).target =
      A + beta*(B+C) + plain z (batch a b g beta).weights := by
  rw [← ha,← hb,← hg]
  simp only [batch,appendDot,scaleDot]; grind

def switched (g : Claim D F) (ws : Wires D F) : Claim D F :=
  ⟨carryRow g.weights ws,eval g.target ws⟩

theorem switchDot (z : D → F) (g : Claim D F) (ws : Wires D F) (s : F)
    (start : g.target = s + plain z g.weights) :
    (switched g ws).target =
      rounds s clearPair (ws.map (decode z)) + plain z (switched g ws).weights := by
  simp only [switched,start,propagate]

variable {I J : Type}

def total (xs : List I) (f : I → F) : F :=
  xs.foldr (fun i a => f i + a) 0

omit [IsCharP F 2] in
theorem sumAdd (xs : List I) (f g : I → F) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp only [total,List.foldr_nil]; grind
  | cons i xs ih => simp only [total,List.foldr_cons] at *; rw [ih]; grind

omit [IsCharP F 2] in
theorem factor (xs : List I) (a : F) (f : I → F) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => simp only [total,List.foldr_nil]; grind
  | cons i xs ih => simp only [total,List.foldr_cons] at *; rw [ih]; grind

omit [IsCharP F 2] in
theorem exchange (xs : List I) (ys : List J) (f : I → J → F) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change (0:F) = total ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons j ys ih => change (0:F) = 0 + total ys (fun _ => 0); rw [← ih]; grind
  | cons i xs ih =>
    change total ys (f i) + total xs (fun k => total ys (f k)) =
      total ys (fun j => f i j + total xs (fun k => f k j))
    rw [ih,sumAdd]

omit [IsCharP F 2] in
theorem additive (xs : List I) (l : F → F) (add : ∀ a b, l (a+b) = l a + l b)
    (f : I → F) : l (total xs f) = total xs (fun i => l (f i)) := by
  induction xs with
  | nil => change l 0 = 0; have h := add 0 0; grind
  | cons i xs ih => simp only [total,List.foldr_cons] at *; rw [add,ih]

theorem square (xs : List I) (f : I → F) :
    total xs f * total xs f = total xs (fun i => f i * f i) :=
  additive xs (fun x => x*x) (by intros; grind) f

omit [IsCharP F 2] in
theorem rowDot (z : D → F) (xs : List I) (addr : I → D) (f : I → F) :
    plain z (xs.map fun i => (addr i,f i)) = total xs (fun i => f i * z (addr i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,plain,total,List.foldr_cons] at *; rw [ih]

abbrev Lane := Fin 128
def lanes := List.finRange 128

-- Field interface. The dual pairing and reconstruction concern only the
-- fixed basis, independently of any circuit, witness, pads or challenges.
structure Basis (F : Type) [Field F] where
  bit : Lane → F → F
  unit : Lane → F
  dual : Lane → F
  tr : F → F
  rho : F
  binary : ∀ i x, bit i x = 0 ∨ bit i x = 1
  expand : ∀ x, total lanes (fun i => bit i x * unit i) = x
  linear : ∀ x y, tr (x+y) = tr x + tr y
  pairing : ∀ i x, tr (dual i * x) = bit i x
  frobenius : ∀ x, tr (x*x) = tr x
  one : tr rho = 1

omit [IsCharP F 2] in
theorem bitAdd (b : Basis F) (i : Lane) (x y : F) :
    b.bit i (x+y) = b.bit i x + b.bit i y := by
  rw [← b.pairing,← b.pairing,← b.pairing,
    show b.dual i * (x+y) = b.dual i*x + b.dual i*y by grind,b.linear]

omit [IsCharP F 2] in
theorem pullBit (b : Basis F) (l : F → F) (add : ∀ x y, l (x+y) = l x + l y)
    (i : Lane) (x y : F) : l (b.bit i x * y) = b.bit i x * l y := by
  have h := add 0 0
  rcases b.binary i x with h' | h' <;> rw [h'] <;> grind

-- 'columns' pairs each payload address with its packed equality weight.
-- lane contains the equality weights times the final sumcheck coefficient.
structure Tensor (D F : Type) where
  columns : Row D F
  lane : Lane → F

def clearEval (b : Basis F) (t : Tensor D F) (z : D → F) :=
  total t.columns fun w =>
    total lanes fun j => b.bit j (z w.1) * (w.2 * t.lane j)

def slice (b : Basis F) (t : Tensor D F) (z : D → F) (k : Lane) :=
  total t.columns fun w => b.bit k w.2 * z w.1

def image (b : Basis F) (t : Tensor D F) (z : D → F) (i : Lane) :=
  total lanes fun k => total lanes fun j =>
    b.bit i (b.unit k * t.lane j) * (b.dual j * slice b t z k)

-- Expand the bit-linear map on a weight, then contract it with a word.
omit [IsCharP F 2] in
theorem coord (b : Basis F) (i : Lane) (x y : F) :
    total lanes (fun k => b.bit k x * b.bit i (b.unit k * y)) = b.bit i (x*y) := by
  have h : total lanes (fun k => b.bit k x * (b.unit k * y)) = x*y := by
    simp only [show ∀ k, b.bit k x * (b.unit k*y) = y*(b.bit k x*b.unit k) by intros; grind]
    rw [factor,b.expand]; grind
  rw [← h,additive _ _ (bitAdd b i)]
  simp only [pullBit b _ (bitAdd b i)]

omit [IsCharP F 2] in
theorem reverseThree {K : Type} (xs : List I) (ys : List J) (ks : List K) (f : I → J → K → F) :
    total xs (fun i => total ys (fun j => total ks (f i j))) =
      total ks (fun k => total ys (fun j => total xs (fun i => f i j k))) := by
  rw [exchange]
  conv => lhs; arg 2; ext j; rw [exchange]
  rw [exchange ys ks]

omit [IsCharP F 2] in
theorem imageWords (b : Basis F) (t : Tensor D F) (z : D → F) (i : Lane) :
    image b t z i = total t.columns fun w => total lanes fun j =>
      b.bit i (w.2 * t.lane j) * (b.dual j * z w.1) := by
  unfold image slice
  simp only [← factor]
  rw [reverseThree]
  congr 1; funext w; congr 1; funext j
  simp only [show ∀ k, b.bit i (b.unit k*t.lane j) * (b.dual j * (b.bit k w.2 * z w.1)) =
    (b.dual j * z w.1) * (b.bit k w.2 * b.bit i (b.unit k*t.lane j)) by intros; grind]
  rw [factor,coord]; grind

omit [IsCharP F 2] in
theorem imageTrace (b : Basis F) (t : Tensor D F) (z : D → F) (i : Lane) :
    b.tr (image b t z i) = b.bit i (clearEval b t z) := by
  rw [imageWords,clearEval]
  simp only [additive _ _ b.linear,additive _ _ (bitAdd b i),pullBit b _ b.linear,
    pullBit b _ (bitAdd b i),b.pairing]
  congr 1; funext w; congr 1; funext j; grind

def packed (b : Basis F) (t : Tensor D F) (g : Lane → F) (x : F) :=
  total lanes fun k => b.bit k x * total lanes fun j =>
    b.dual j * total lanes fun i => g i * b.bit i (b.unit k * t.lane j)

omit [IsCharP F 2] in
theorem packedWord (b : Basis F) (t : Tensor D F) (g : Lane → F) (x y : F) :
    packed b t g x * y = total lanes fun i => g i * total lanes fun j =>
      b.bit i (x * t.lane j) * (b.dual j * y) := by
  rw [show packed b t g x * y = y * packed b t g x by grind]
  unfold packed
  simp only [← factor]
  rw [reverseThree]
  congr 1; funext i; congr 1; funext j
  simp only [show ∀ k, y * (b.bit k x * (b.dual j * (g i * b.bit i (b.unit k*t.lane j)))) =
    (g i * b.dual j * y) * (b.bit k x * b.bit i (b.unit k*t.lane j)) by intros; grind]
  rw [factor,coord]; grind

def wordRow (b : Basis F) (t : Tensor D F) (g : Lane → F) : Row D F :=
  t.columns.map fun w => (w.1,packed b t g w.2)

omit [IsCharP F 2] in
theorem packedDot (b : Basis F) (t : Tensor D F) (z : D → F) (g : Lane → F) :
    plain z (wordRow b t g) = total lanes (fun i => g i * image b t z i) := by
  rw [wordRow,rowDot]
  simp only [packedWord,imageWords,← factor]
  rw [exchange t.columns lanes]

-- Trace packing sends these offsets plus seed^2 + seed. Its rho is the
-- fixed trace-one element, unrelated to the layer's batching challenge.
def offset (b : Basis F) (t : Tensor D F) (z : D → F) (g : Claim D F) (i : Lane) :=
  b.dual i * plain z g.weights + b.bit i g.target * b.rho + image b t z i

theorem zeroOffset (b : Basis F) (t : Tensor D F) (z : D → F) (g : Claim D F)
    (terminal : g.target = clearEval b t z + plain z g.weights) (i : Lane) :
    b.tr (offset b t z g i) = 0 := by
  rw [offset,b.linear,b.linear,b.pairing,pullBit b _ b.linear,b.one,imageTrace,terminal,bitAdd]
  grind

-- Explicit solution of y^2 + y = x for trace-zero x. The only extra
-- field fact used here is that tr computes the actual 128-term trace.
def power (x : F) : Nat → F
  | 0 => x
  | n+1 => power x n * power x n

def partialTrace (x : F) : Nat → F
  | 0 => 0
  | n+1 => partialTrace x n + power x n

def liftSeed (x rho : F) : Nat → F
  | 0 => 0
  | n+1 => liftSeed x rho n + partialTrace x n * power rho n

theorem shiftTrace (x : F) (n : Nat) :
    partialTrace x n * partialTrace x n + x = partialTrace x (n+1) := by
  induction n with
  | zero => simp only [partialTrace,power]; grind
  | succ n ih =>
    simp only [partialTrace,power] at *; grind

theorem telescopes (x rho : F) (n : Nat) :
    liftSeed x rho n * liftSeed x rho n + x * (partialTrace rho n * partialTrace rho n) =
      liftSeed x rho n + partialTrace x n * power rho n := by
  induction n with
  | zero => simp only [partialTrace,liftSeed]; grind
  | succ n ih =>
    rw [liftSeed,← shiftTrace x n,power]; simp only [partialTrace]; grind

theorem solve (b : Basis F) (traceLaw : ∀ x, b.tr x = partialTrace x 128)
    (x : F) (zero : b.tr x = 0) :
    liftSeed x b.rho 128 * liftSeed x b.rho 128 + liftSeed x b.rho 128 = x := by
  have eq := telescopes x b.rho 128
  rw [← traceLaw,← traceLaw,b.one,zero] at eq; grind

def values (s off : Lane → F) (i : Lane) := s i * s i + s i + off i
def response (s d : Lane → F) (u : F) := u + total lanes (fun i => d i * s i)

theorem traceAccept (b : Basis F) (s off : Lane → F) (zero : ∀ i, b.tr (off i) = 0)
    (i : Lane) : b.tr (values s off i) = 0 := by
  rw [values,b.linear,b.linear,b.frobenius,zero]; grind

-- For fixed upstream state this is a permutation of all fresh seeds and
-- the blind. The challenge d may inspect every trace message. The inverse
-- recovers the blind from A after reconstructing those same messages.
abbrev Tape128 (F : Type) := (Lane → F) × F

def shift (b : Basis F) (off s : Lane → F) (i : Lane) :=
  s i + liftSeed (off i) b.rho 128

def expose (off : Lane → F) (d : (Lane → F) → Lane → F) (r : Tape128 F) : Tape128 F :=
  let vs := values r.1 off
  (vs,response r.1 (d vs) r.2)

def translate (b : Basis F) (off : Lane → F) (d : (Lane → F) → Lane → F)
    (r : Tape128 F) : Tape128 F :=
  (shift b off r.1,(expose off d r).2)

def untranslate (b : Basis F) (off : Lane → F) (d : (Lane → F) → Lane → F)
    (r : Tape128 F) : Tape128 F :=
  let s := shift b off r.1
  (s,response s (d (values s off)) r.2)

def simulated (r : Tape128 F) : Tape128 F := (values r.1 (fun _ => 0),r.2)

theorem traceInverse (b : Basis F) (off : Lane → F)
    (d : (Lane → F) → Lane → F) (r : Tape128 F) :
    untranslate b off d (translate b off d r) = r ∧
    translate b off d (untranslate b off d r) = r := by
  have twice (s : Lane → F) : shift b off (shift b off s) = s := by
    funext i; unfold shift; grind
  have cancel (s q : Lane → F) (u : F) : response s q (response s q u) = u := by
    unfold response; grind
  constructor
  · simp only [translate,untranslate,expose,twice,cancel]
  · simp only [translate,untranslate,expose,twice,cancel]

theorem seedPermutation (b : Basis F) (traceLaw : ∀ x, b.tr x = partialTrace x 128)
    (off : Lane → F) (zero : ∀ i, b.tr (off i) = 0)
    (d : (Lane → F) → Lane → F) (r : Tape128 F) :
    untranslate b off d (translate b off d r) = r ∧
    translate b off d (untranslate b off d r) = r ∧
    simulated (translate b off d r) = expose off d r := by
  have inv := traceInverse b off d r
  refine ⟨inv.1,inv.2,?_⟩
  · refine Prod.ext ?_ rfl
    funext i
    change values (shift b off r.1) (fun _ => 0) i = values r.1 off i
    unfold values shift
    have eq := solve b traceLaw (off i) (zero i)
    grind

-- The seed row is followed by the blind and its committed square.
structure TraceSlots (D : Type) where
  seed : Lane → D
  blind : D
  sq : D

def gamma (d : Lane → F) (i : Lane) := d i * d i

def seedRow (a : TraceSlots D) (d : Lane → F) (eta : F) : Row D F :=
  (lanes.map fun i => (a.seed i,gamma d i + eta*d i)) ++ [(a.blind,eta),(a.sq,1)]

def pack (b : Basis F) (t : Tensor D F) (a : TraceSlots D) (g : Claim D F)
    (vs d : Lane → F) (A eta : F) : Claim D F :=
  let y := gamma d
  ⟨wordRow b t y ++ scale (total lanes (fun i => y i * b.dual i)) g.weights ++
    seedRow a d eta,
    total lanes (fun i => y i * vs i) +
      b.rho * total lanes (fun i => y i * b.bit i g.target) + A*A + eta*A⟩

theorem seedDot (z : D → F) (a : TraceSlots D) (d : Lane → F) (eta : F)
    (sq : z a.sq = z a.blind * z a.blind) :
    let s := z ∘ a.seed
    let A := response s d (z a.blind)
    plain z (seedRow a d eta) =
      total lanes (fun i => gamma d i * (s i * s i + s i)) + A*A + eta*A := by
  simp only [seedRow,appendDot,plain,rowDot,response,Function.comp_apply,sq,gamma]
  have split (u v w y : F) : (u + y*v) * w = u*w + y*(v*w) := by grind
  have coeff (u v : F) : u*u*(v*v+v) = u*u*v + u*v*(u*v) := by grind
  simp only [split,coeff,sumAdd,factor,← square]
  grind

omit [IsCharP F 2] in
theorem combine (b : Basis F) (t : Tensor D F) (z : D → F) (g : Claim D F)
    (s y : Lane → F) :
    total lanes (fun i => y i * values s (offset b t z g) i) =
      total lanes (fun i => y i * (s i*s i+s i)) +
      (total lanes (fun i => y i * b.dual i) * plain z g.weights +
      b.rho * total lanes (fun i => y i * b.bit i g.target) +
      total lanes (fun i => y i * image b t z i)) := by
  have split (a c e f u v : F) :
      a * (c + (e*u + f*b.rho + v)) =
        a*c + (u*(a*e) + b.rho*(a*f) + a*v) := by grind
  simp only [values,offset,split,sumAdd,factor]; grind

-- This dot identity is independent of the trace-zero test. Both properties
-- are required below. It also applies when the mask multiplier vanishes.
theorem packedOpening (b : Basis F) (t : Tensor D F) (z : D → F) (a : TraceSlots D)
    (g : Claim D F) (vs d : Lane → F) (A eta : F)
    (hv : vs = values (z ∘ a.seed) (offset b t z g))
    (ha : A = response (z ∘ a.seed) d (z a.blind))
    (sq : z a.sq = z a.blind * z a.blind) :
    let out := pack b t a g vs d A eta
    plain z out.weights = out.target := by
  simp only [pack,appendDot,scaleDot,packedDot,seedDot z a d eta sq,hv,ha,combine]
  grind

end

-- A simulated path keeps its public trace tape separate from the real
-- committed words. d is selected after the trace values, eta after A.
structure Path (D F : Type) where
  layer : Ports D F
  arithmetic : Claim D F
  binary : Claim D F
  beta : F
  ring : Wires D F
  tensor : Tensor D F
  addr : TraceSlots D
  coins : Tape128 F
  d : (Lane → F) → Lane → F
  eta : F

def terminal (p : Public D F) (v : View D F) (r : Path D F) :=
  let added := extra r.layer v.msg (p.tau v.pins v.msg.1)
  switched (batch r.arithmetic r.binary added r.beta) r.ring

def opening (b : Basis F) (p : Public D F) (v : View D F) (r : Path D F) :=
  let m := simulated r.coins
  pack b r.tensor r.addr (terminal p v r) m.1 (r.d m.1) m.2 r.eta

-- The ordinary unmasked bit sumcheck must work on the enlarged clear
-- projection. Its terminal equality contains no secret mask correction.
-- The real payload must install the recovered trace coins jointly with
-- all earlier words. In particular a changed blind changes its square too.
structure Inputs (b : Basis F) (p : Public D F) (w : Secret D F) (v : View D F)
    (r : Path D F) (h : Clear F) (A B : F) : Prop where
  routed : Routed p w v r.layer h
  arith : r.arithmetic.target + plain (payloadAt p w v) r.arithmetic.weights = A
  binary : r.binary.target + plain (payloadAt p w v) r.binary.weights = B
  clear :
    let z := payloadAt p w v
    rounds (A + r.beta*(B + contribution r.layer h)) clearPair (r.ring.map (decode z)) =
      clearEval b r.tensor z
  installed :
    let z := payloadAt p w v
    let off := offset b r.tensor z (terminal p v r)
    let realCoins := untranslate b off r.d r.coins
    (z ∘ r.addr.seed) = realCoins.1 ∧ z r.addr.blind = realCoins.2 ∧
      z r.addr.sq = z r.addr.blind * z r.addr.blind

variable {b : Basis F} {p : Public D F} {w : Secret D F} {v : View D F}
  {r : Path D F} {h : Clear F} {A B : F}

theorem terminalEq (a : Inputs b p w v r h A B) :
    let z := payloadAt p w v
    let g := terminal p v r
    g.target = clearEval b r.tensor z + plain z g.weights := by
  have batchEq := batchDot _ _ _ _ r.beta _ _ _ a.arith a.binary (extraDot a.routed)
  have e := switchDot _ _ r.ring _ batchEq
  rw [a.clear] at e
  exact e

-- No hypothesis about the final dot product or the trace-zero checks.
theorem transport (law : ∀ x, b.tr x = partialTrace x 128) (a : Inputs b p w v r h A B) :
    (∀ i, b.tr ((simulated r.coins).1 i) = 0) ∧
    Opens p w v (opening b p v r) ∧
    ∀ pads, dot (mix p.mixer (payloadAt p w v) pads)
      (extend p.mixer (opening b p v r).weights) = (opening b p v r).target := by
  let z := payloadAt p w v
  let g := terminal p v r
  let off := offset b r.tensor z g
  let u := untranslate b off r.d r.coins
  have zero := zeroOffset b r.tensor z g (terminalEq a)
  have msg : simulated r.coins = expose off r.d u := by
    have e := (seedPermutation b law off zero r.d u).2.2
    rw [(seedPermutation b law off zero r.d r.coins).2.1] at e
    exact e
  obtain ⟨hs,hu,sq⟩ := a.installed
  change z r.addr.blind = u.2 at hu
  have hv : (simulated r.coins).1 = values (z ∘ r.addr.seed) off := by
    rw [msg,hs]; rfl
  have ha : (simulated r.coins).2 =
      response (z ∘ r.addr.seed) (r.d (simulated r.coins).1) (z r.addr.blind) := by
    rw [msg,hs,hu]; rfl
  have dotEq : Opens p w v (opening b p v r) :=
    packedOpening b r.tensor z r.addr g _ _ _ r.eta hv ha sq
  refine ⟨?_,dotEq,fun pads => (anchorInvariant p _ z pads).2 dotEq⟩
  rw [hv]; exact traceAccept b _ _ zero

-- Instantiates the certificate consumed by Joint.conditionalZK. Coverage
-- is still required for these particular rows on each included path.
theorem certificate (law : ∀ x, b.tr x = partialTrace x 128) (a : Inputs b p w v r h A B)
    (rows : OnlyTarget p v (opening b p v r)) : Good p w v :=
  targetCriterion _ _ _ _ rows (transport law a).2.1

-- Compose three triangular permutations at fixed pins. The unmasked ring
-- coefficients may depend on the layer transcript and the preceding ring
-- messages. Trace offsets and the challenge rule may depend on both.
-- This does not permute the pads that produced the pins in the first place.
abbrev Stream (F : Type) := Tape F × List F × Tape128 F

structure Strategy (F : Type) where
  layer : List F → F
  tau : List F → F
  ring : Tape F → List F → F
  off : Tape F → List F → Lane → F
  challenge : Tape F → List F → (Lane → F) → Lane → F

def forward (b : Basis F) (s : Strategy F) (x : Stream F) : Stream F :=
  let m := send s.layer s.tau x.1
  let y := encode (s.ring m) [] x.2.1
  (m,y,translate b (s.off m y) (s.challenge m y) x.2.2)

def backward (b : Basis F) (s : Strategy F) (x : Stream F) : Stream F :=
  let m := x.1
  let y := x.2.1
  (recover s.layer s.tau m,Layer.decode (s.ring m) [] y,
    untranslate b (s.off m y) (s.challenge m y) x.2.2)

theorem streamPermutation (law : ∀ x, b.tr x = partialTrace x 128)
    (s : Strategy F) (x : Stream F) :
    let m := send s.layer s.tau x.1
    let y := encode (s.ring m) [] x.2.1
    backward b s (forward b s x) = x ∧ forward b s (backward b s x) = x ∧
    (forward b s x).1.1.length = x.1.1.length ∧ (forward b s x).2.1.length = x.2.1.length ∧
    ((∀ i, b.tr (s.off m y i) = 0) →
      simulated (forward b s x).2.2 = expose (s.off m y) (s.challenge m y) x.2.2) := by
  refine ⟨?_,?_,(sameLength _ _ _).1,(sameLength _ _ _).1,?_⟩
  · simp only [backward,forward,(bijection _ _ _).1,(inverseStream _ _ _).1,
      (traceInverse _ _ _ _).1]
  · simp only [forward,backward,(bijection _ _ _).2,(inverseStream _ _ _).2,
      (traceInverse _ _ _ _).2]
  · intro zero
    exact (seedPermutation b law _ zero _ _).2.2

-- One public path per simulator tape and view, shared across all witnesses.
-- No final opening hypothesis. The external hybrids must still account for
-- the joint distribution of committed payloads and the causal public view.
theorem jointTransport {E W T : Type} (law : ∀ x, b.tr x = partialTrace x 128)
    (u : Uniform F) (es : List E) (env : Surrounding E D F T)
    (secret : W → E → Secret D F) (path : E → View D F → Path D F)
    (actual ideal : W → List T) (authLoss restLoss : Nat)
    (nonempty : 0 < es.length * u.coins.length)
    (sizes : ∀ w, (actual w).length = es.length * u.coins.length ∧
      (ideal w).length = es.length * u.coins.length)
    (auth : ∀ w test, Near (hits (actual w) test) (hits (ideal w) test) authLoss)
    (rest : ∀ w test, Near (hits (ideal w) test) (hybrid u es env (secret w) test) restLoss)
    (inputs : ∀ w e v, Reachable u (env.setup e) v → env.good e v = true →
      ∃ h A B, Inputs b (env.setup e) (secret w e) v (path e v) h A B)
    (rows : ∀ e v, Reachable u (env.setup e) v → env.good e v = true →
      OnlyTarget (env.setup e) v (opening b (env.setup e) v (path e v))) :
    0 < (simulator u es env).length ∧
    ∀ w, (simulator u es env).length = (actual w).length ∧
      ∀ test, Near (hits (actual w) test) (hits (simulator u es env) test)
        (authLoss + restLoss + badPaths u es env) := by
  apply conditionalZK u es env secret actual ideal authLoss restLoss nonempty sizes auth rest
  intro w e v reach ok
  obtain ⟨_,_,_,a⟩ := inputs w e v reach ok
  exact certificate law a (rows e v reach ok)

#print axioms streamPermutation
#print axioms jointTransport
#print axioms extraDot
#print axioms terminalEq
#print axioms seedPermutation
#print axioms transport
#print axioms certificate

end Layer.Transport
