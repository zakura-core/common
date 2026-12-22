/- After W375Direct. Classify draws using any 31 distinct parameters.
   The pivot check has one right hand side, the payload difference. -/
import W375Direct
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

def equation (m : Mixer Data F) (a : Data → F) (q : Q F) : Q F :=
  ⟨padRow m q.row,signal m a q.row⟩

def corrects (p : Public Data F) (s : Wide F) (a : Data → F) (x : F) :=
  checkRows p.mixer ⟨[],0⟩ ((freeRows s x).map (equation p.mixer a))

theorem exactTest (p : Public Data F) (s : Wide F) (a : Data → F) (x : F) :
    corrects p s a x = true ↔ Can p s a x := by
  rw [corrects,checkExact p _ _ ⟨a,rfl⟩]
  have row (w : Data → F) (r : Pads F) (q : Q F) :
      Holds (mix p.mixer w r) (equation p.mixer a q) ↔ dot (mix p.mixer a r) q.row = 0 := by
    simp only [Holds,equation,padEval,mixed p.mixer a]; grind
  constructor
  · intro h
    obtain ⟨r,hr⟩ := h a rfl
    have get (q) (hq : q ∈ freeRows s x) :=
      (row a r q).1 (hr _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    exact ⟨r,fun q hq => get q (List.mem_append_left _ hq),
      fun j => get _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))⟩
  · rintro ⟨r,f,m⟩ w _
    refine ⟨r,?_⟩
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    apply (row w r q).2
    rcases List.mem_append.mp hq with h|h
    · exact f q h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact m j

-- Exclude zero only from the 31 probes. The full experiment retains it.
def probes (e : Experiment F) := (e.field.elems.erase 0).take 31

omit [IsCharP F 2] in
theorem probesSpec (e : Experiment F) :
    (probes e).length = 31 ∧ (probes e).Nodup ∧ 0 ∉ probes e := by
  refine ⟨?_,(e.field.nd.erase _).take,fun h => ?_⟩
  · rw [probes,List.length_take,List.length_erase_of_mem (e.field.all 0),e.size]
    decide
  · exact (e.field.nd.not_mem_erase (a := 0)) (List.mem_of_mem_take h)

def scarce (e : Experiment F) (p : Public Data F) (s : Wide F) (a : Data → F) :=
  decide (hits (probes e) (corrects p s a) ≤ 15)

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem partition (xs : List F) (f : F → Bool) :
    hits xs f + hits xs (fun x => !(f x)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [hits,h] at * <;> omega

-- Both conclusions count the entire field, including the sampled points.
theorem dichotomy (e : Experiment F) (p : Public Data F) (s : Wide F) (a : Data → F) :
    let f := corrects p s a
    if scarce e p s a then hits e.field.elems f ≤ 15
    else hits e.field.elems (fun x => !(f x)) ≤ 15 := by
  let f := corrects p s a
  let xs := e.field.elems
  let ys := probes e
  have len : ys.length = 31 := (probesSpec e).1
  have good (l : List F) (x) (hx : x ∈ l.filter f) :=
    (exactTest p s a x).1 (List.mem_filter.mp hx).2
  have bad (l : List F) (x) (hx : x ∈ l.filter (fun x => !(f x))) : ¬Can p s a x := by
    intro h
    have k := (List.mem_filter.mp hx).2
    change !(corrects p s a x) = true at k
    rw [(exactTest p s a x).2 h] at k; contradiction
  have part := partition ys f
  have nx : xs.Nodup := e.field.nd
  have ny : ys.Nodup := (probesSpec e).2.1
  dsimp only
  split
  next h =>
    have b : hits ys f ≤ 15 := of_decide_eq_true h
    have small : hits xs f ≤ 15 := by
      apply Classical.byContradiction; intro many
      have bound : hits ys (fun x => !(f x)) ≤ 15 :=
        fewFailures p s a _ _ (ny.filter _) (nx.filter _) (bad ys) (good xs)
          (show 16 ≤ hits xs f by omega)
      omega
    exact small
  next h =>
    have b : ¬hits ys f ≤ 15 := fun le => h (decide_eq_true le)
    exact fewFailures p s a _ _ (nx.filter _) (ny.filter _) (bad xs) (good ys)
      (show 16 ≤ hits ys f by omega)

#print axioms exactTest
#print axioms dichotomy
end Layer.Direct
