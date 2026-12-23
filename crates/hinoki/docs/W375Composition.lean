/-
  Two domain-separated classical random oracles. Check after W375Salted
  using the same LEAN_PATH. Counts share a denominator. A list of jobs fixes the
  randomness outside one oracle experiment. Repetition gives multiplicity.
  The seed observer sees both streams, but never the seeds. The leaf
  observer sees the labels and requests openings. The two descriptions
  agree on the intermediate distribution, including any auxiliary
  randomness. No concrete XOF, Fiat-Shamir or Rust refinement is assumed.
-/
import W375Salted
namespace Layer.Salted
open Joint
variable {I S R H T K : Type} [DecidableEq I] [DecidableEq S] [DecidableEq R]

structure Job (I S R H T : Type) where
  plan : Plan I R H
  see : Observer I S R H T

def game (u : Universe I S R H) (jobs : List (Job I S R H T))
    (play : Plan I R H → Observer I S R H T → Coins I S R H → T) :=
  jobs.flatMap fun j => u.worlds.map (play j.plan j.see)

omit [DecidableEq I] [DecidableEq S] [DecidableEq R] in
theorem gameSize (u : Universe I S R H) (jobs : List (Job I S R H T))
    (play : Plan I R H → Observer I S R H T → Coins I S R H → T) :
    (game u jobs play).length = jobs.length * u.worlds.length := by
  induction jobs with
  | nil => simp [game]
  | cons j jobs ih =>
    simp only [game,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at *
    omega

-- A query gets the entire ideal expansion at the chosen seed. A caller
-- needing only a block can project it out. K is the type of a stream.
inductive StreamClient (S K T : Type) where
| done (value : T)
| ask (seed : S) (next : K → StreamClient S K T)

def embed : StreamClient S K T → Client Bool S Unit K T
| .done t => .done t
| .ask s k => .ask s () (fun h => embed (k h))

def readStream (oracle : S → K) : StreamClient S K T → T
| .done t => t
| .ask s k => readStream oracle (k (oracle s))

abbrev StreamObserver (S K T : Type) := (Bool → K) → StreamClient S K T

def seedJob (see : StreamObserver S K T) : Job Bool S Unit K T :=
  ⟨⟨fun _ => true,fun _ => (),fun _ _ => ()⟩,fun streams => embed (see streams)⟩

variable (see : StreamObserver S K T) (c : Coins Bool S Unit K)

omit [DecidableEq S] in
theorem keyed :
    actualBoth (seedJob see).plan (seedJob see).see c =
    readStream (fun s => c.table s ())
      (see (fun i => c.table (c.salt i) ())) := by
  change run (fun _ => ()) c.salt c.table
    (embed (see (fun i => c.table (c.salt i) ()))) = _
  induction see (fun i => c.table (c.salt i) ()) with
  | done => rfl
  | ask s k ih => rw [embed,run,readStream]; exact ih _

theorem freshStreams :
    idealBoth (seedJob see).plan (seedJob see).see c =
    readStream (fun s => c.table s ()) (see c.label) := by
  change simulate (fun _ => ()) c.salt c.label c.table (embed (see c.label)) = _
  induction see c.label with
  | done => rfl
  | ask s k ih => rw [embed,simulate,readStream]; exact ih _

def Bounded (jobs : List (Job I S R H T)) (q : Nat) :=
  ∀ j ∈ jobs, ∀ labels, Budget q (j.see labels)

theorem gameBound (u : Universe I S R H) (jobs : List (Job I S R H T)) (q : Nat)
    (budget : Bounded jobs q) (test : T → Bool) :
    Near (u.salts.length * hits (game u jobs actualBoth) test)
      (u.salts.length * hits (game u jobs idealBoth) test)
      ((game u jobs actualBoth).length * (u.ids.length * (u.ids.length - 1 + q))) := by
  induction jobs with
  | nil => simp [game,hits,Near]
  | cons j jobs ih =>
    have prev := ih (fun k hk => budget k (by simp [hk]))
    have cur := saltedBound u j.plan j.see q (budget j (by simp)) test
    have eq : u.ids.length * (u.worlds.length * (u.ids.length - 1 + q)) =
        u.worlds.length * (u.ids.length * (u.ids.length - 1 + q)) := by
      rw [← Nat.mul_assoc,Nat.mul_comm u.ids.length, Nat.mul_assoc]
    rw [eq] at cur
    simp only [Near,game,hits,List.flatMap_cons,List.filter_append,List.filter_map,
      List.length_append,List.length_map,Nat.mul_add,Nat.add_mul] at prev cur ⊢
    omega

-- The stream and leaf games can enumerate their independent tapes in
-- different orders. Their common intermediate game must match exactly.
def cost (n q : Nat) := n * (n - 1 + q)

theorem authentication (seeds : Universe Bool S Unit K) (leaves : Universe I S R H)
    (streams : List (StreamObserver S K T)) (jobs : List (Job I S R H T))
    (seedBits : seeds.salts.length = 2^256) (saltBits : leaves.salts.length = 2^256)
    (two : seeds.ids.length = 2)
    (qs qh : Nat) (bs : Bounded (streams.map seedJob) qs) (bh : Bounded jobs qh)
    (same : (game seeds (streams.map seedJob) idealBoth).Perm (game leaves jobs actualBoth))
    (test : T → Bool) :
    let real := game seeds (streams.map seedJob) actualBoth
    Near (2^256 * hits real test) (2^256 * hits (game leaves jobs idealBoth) test)
      (real.length * (cost 2 qs + cost leaves.ids.length qh)) := by
  have a := gameBound seeds _ qs bs test
  have b := gameBound leaves jobs qh bh test
  have len : (game leaves jobs actualBoth).length =
      (game seeds (streams.map seedJob) actualBoth).length := by
    rw [← same.length_eq,gameSize,gameSize]
  have eq : hits (game seeds (streams.map seedJob) idealBoth) test =
      hits (game leaves jobs actualBoth) test := (same.filter test).length_eq
  rw [seedBits,two,eq] at a
  rw [saltBits,len] at b
  dsimp only [cost]
  rw [Nat.mul_add]
  unfold Near at *
  omega

-- A single observer can interleave calls to both oracles with openings.
-- Supplying a table for one kind of call yields a client for the other.
abbrev Stream (I S : Type) := I → S
abbrev Keys (I S : Type) := Coins Bool S Unit (Stream I S)
abbrev Seeds (I S : Type) := Universe Bool S Unit (Stream I S)

inductive Dialog (I S R H T : Type) where
| done (t : T)
| ask (s : S) (r : R) (next : H → Dialog I S R H T)
| reveal (i : I) (next : S → R → Dialog I S R H T)
| expand (s : S) (next : Stream I S → Dialog I S R H T)

def leavesOnly (o : S → Stream I S) : Dialog I S R H T → Client I S R H T
| .done t => .done t
| .ask s r k => .ask s r (fun h => leavesOnly o (k h))
| .reveal i k => .reveal i (fun s r => leavesOnly o (k s r))
| .expand s k => leavesOnly o (k (o s))

def seedsOnly (rows : I → R) (c : Coins I S R H) :
    Dialog I S R H T → StreamClient S (Stream I S) T
| .done t => .done t
| .ask s r k => seedsOnly rows c (k (c.table s r))
| .reveal i k => seedsOnly rows c (k (c.salt i) (rows i))
| .expand s k => .ask s (fun v => seedsOnly rows c (k v))

omit [DecidableEq I] [DecidableEq S] [DecidableEq R] in
theorem interleave (o : S → Stream I S) (rows : I → R) (c : Coins I S R H)
    (d : Dialog I S R H T) :
    readStream o (seedsOnly rows c d) = run rows c.salt c.table (leavesOnly o d) := by
  induction d with
  | done => rfl
  | ask s r k ih => rw [seedsOnly,leavesOnly,run]; exact ih _
  | reveal i k ih => rw [seedsOnly,leavesOnly,run]; exact ih _ _
  | expand s k ih => rw [seedsOnly,leavesOnly,readStream]; exact ih _

-- Number the leaves of each tree from the start of its own stream. Extend
-- each tree's ordering to a permutation of the union by unused positions.
structure Layout (I : Type) where
  pos : Bool → I → I
  leaf : Bool → I → I
  left : ∀ b i, leaf b (pos b i) = i
  right : ∀ b i, pos b (leaf b i) = i

structure Session (I S R H T : Type) where
  plan : Plan I R H
  layout : Layout I
  observer : (I → H) → Dialog I S R H T

def Session.assign (d : Session I S R H T) (streams : Bool → Stream I S) (i : I) :=
  let b := d.plan.first i
  streams b (d.layout.pos b i)

def Session.streams (d : Session I S R H T) (c : Coins I S R H) :
    StreamObserver S (Stream I S) T := fun streams =>
  let m := {c with salt := d.assign streams}
  let rows := committed d.plan m
  seedsOnly rows m (d.observer (fun i => m.table (m.salt i) (rows i)))

def Session.leaves (d : Session I S R H T) (k : Keys I S) : Job I S R H T :=
  ⟨d.plan,fun labels => leavesOnly (fun s => k.table s ()) (d.observer labels)⟩

-- Reindex the fresh stream tape without assuming two games are equal.
-- Move the used stream entries into the salt vector, preserving unused
-- entries and both oracle tables. The reverse map restores all coins.
def exchange (d : Session I S R H T) (p : Coins I S R H × Keys I S) :
    Keys I S × Coins I S R H :=
  let streams := fun b j =>
    let i := d.layout.leaf b j
    if d.plan.first i = b then p.1.salt i else p.2.label b j
  ({p.2 with label := streams},{p.1 with salt := d.assign p.2.label})

omit [DecidableEq I] [DecidableEq S] [DecidableEq R] in
theorem exchangeTwice (d : Session I S R H T) (p : Coins I S R H × Keys I S) :
    exchange d (exchange d p).swap = p.swap := by
  obtain ⟨⟨s,l,o⟩,⟨a,b,c⟩⟩ := p
  simp only [exchange,Prod.swap,Session.assign]
  congr 2
  · funext i j
    split
    next h => simp [h,d.layout.right]
    · rfl
  · funext i; simp [Session.assign,d.layout.left]

omit [DecidableEq I] [DecidableEq S] [DecidableEq R] in
theorem exchangePerm (u : Seeds I S) (v : Universe I S R H) (d : Session I S R H T) :
    ((pairs v.worlds (fun _ => u.worlds)).map (exchange d)).Perm
      (pairs u.worlds (fun _ => v.worlds)) := by
  have nd : ((pairs v.worlds (fun _ => u.worlds)).map (exchange d)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (distinctPairs _ _ v.nd u.nd)
    intro a b ne eq
    have e := congrArg (fun x => exchange d (Prod.swap x)) eq
    simp only [exchangeTwice] at e
    exact ne (congrArg Prod.swap e)
  apply (List.perm_ext_iff_of_nodup nd (distinctPairs _ _ u.nd v.nd)).2
  intro p
  exact iff_of_true (List.mem_map.mpr ⟨(exchange d p.swap).swap,
    memPairs.mpr ⟨v.complete _,u.complete _⟩,exchangeTwice d p.swap⟩)
    (memPairs.mpr ⟨u.complete _,v.complete _⟩)

omit [DecidableEq I] [DecidableEq R] in
theorem middle (u : Seeds I S) (v : Universe I S R H) (d : Session I S R H T) :
    (game u ((v.worlds.map d.streams).map seedJob) idealBoth).Perm
      (game v (u.worlds.map d.leaves) actualBoth) := by
  let f := fun p : Keys I S × Coins I S R H =>
    actualBoth (d.leaves p.1).plan (d.leaves p.1).see p.2
  have e (c : Coins I S R H) (k : Keys I S) :
      idealBoth (seedJob (d.streams c)).plan (seedJob (d.streams c)).see k =
        f (exchange d (c,k)) := by
    rw [freshStreams]
    unfold Session.streams
    exact interleave _ _ _ _
  have a := (exchangePerm u v d).map f
  simp only [pairs,List.map_flatMap,List.map_map,Function.comp_def] at a
  have ef (c : Coins I S R H) :
      idealBoth (seedJob (d.streams c)).plan (seedJob (d.streams c)).see =
        fun k => f (exchange d (c,k)) := funext (e c)
  simp only [game,List.flatMap_map,List.map_map,Function.comp_def,ef]
  exact a

def realGame (u : Seeds I S) (v : Universe I S R H) (d : Session I S R H T) :=
  game u ((v.worlds.map d.streams).map seedJob) actualBoth

def idealGame (u : Seeds I S) (v : Universe I S R H) (d : Session I S R H T) :=
  game v (u.worlds.map d.leaves) idealBoth

structure Limits (u : Seeds I S) (v : Universe I S R H) : Prop where
  seedBits : u.salts.length = 2^256
  saltBits : v.salts.length = 2^256
  two : u.ids.length = 2

def Within (u : Seeds I S) (v : Universe I S R H) (qs qh : Nat) (d : Session I S R H T) :=
  Bounded ((v.worlds.map d.streams).map seedJob) qs ∧ Bounded (u.worlds.map d.leaves) qh

-- Per-session bounds hold after fixing arbitrary external coins. Sum over
-- them, keeping all multiplicities. The observer's strategy may vary.
theorem commitments (u : Seeds I S) (v : Universe I S R H) (ds : List (Session I S R H T))
    (qs qh : Nat) (sizes : Limits u v) (budget : ∀ d ∈ ds, Within u v qs qh d)
    (test : T → Bool) :
    Near (2^256 * hits (ds.flatMap (realGame u v)) test)
      (2^256 * hits (ds.flatMap (idealGame u v)) test)
      ((ds.flatMap (realGame u v)).length * (cost 2 qs + cost v.ids.length qh)) := by
  induction ds with
  | nil => simp [Near,hits]
  | cons d ds ih =>
    have prev := ih (fun j hj => budget j (by simp [hj]))
    obtain ⟨hs,hh⟩ := budget d (by simp)
    have cur := authentication u v _ _ sizes.seedBits sizes.saltBits sizes.two qs qh hs hh
      (middle u v d) test
    change Near (2^256 * hits (realGame u v d) test) (2^256 * hits (idealGame u v d) test)
      ((realGame u v d).length * (cost 2 qs + cost v.ids.length qh)) at cur
    simp only [Near,hits,List.flatMap_cons,List.filter_append,List.length_append,
      Nat.mul_add,Nat.add_mul] at prev cur ⊢
    omega

-- The recorded wide profile has 16 lanes per leaf, message logs 16 and
-- 12, and inverse-rate logs 7 and 8. Count all leaves, not just openings.
def wideLeaves := 2^(16+7-4) + 2^(12+8-4)

theorem wideCost (qs qh : Nat) :
    cost 2 qs + cost wideLeaves qh = 2 * (1 + qs) + 589824 * (589823 + qh) := by
  rfl

#print axioms keyed
#print axioms freshStreams
#print axioms middle
#print axioms commitments
end Layer.Salted
