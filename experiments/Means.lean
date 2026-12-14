import Liberty
/- A new reconstruction, not an attribution. One affected person, one
   task, one deadline. P p means the prior move (possibly a bundle) is
   permissible. Missing a route is a factual consequence, not a verdict. -/
set_option autoImplicit false
namespace Means
variable {A K : Type} {P : A → Prop} {loss : A → K → Prop}

def Floor (P : A → Prop) (loss : A → K → Prop) := ∀ p, P p → ∃ k, ¬ loss p k
def Safe (P : A → Prop) (loss : A → K → Prop) := ∀ p, P p → ∀ k, ¬ loss p k

-- Conditional obligation. In particular, a nonbinding invitation to answer
-- does NOT supply the first premise. The second tests ability *after* p.
theorem still_due {Response : Type} {owed : A → Prop} {works : A → Response → Prop}
    (persists : ∀ p, P p → owed p) (can : ∀ p, owed p → ∃ r, works p r)
    (needs : ∀ p r, works p r → ∃ k, ¬ loss p k) : Floor P loss := by
  intro p hp
  obtain ⟨r,hr⟩ := can p (persists p hp)
  exact needs p r hr

theorem last_means (floor : Floor P loss) {p : A} (all : ∀ k, loss p k) : ¬ P p := by
  intro hp
  obtain ⟨k,ok⟩ := floor p hp
  exact ok (all k)

-- Stronger than symmetry of persons. Any one channel's possible loss
-- under the code transfers to every peer channel of this same person.
def Peer (P : A → Prop) (loss : A → K → Prop) :=
  ∀ i j, (∃ p, P p ∧ loss p i) → ∃ q, P q ∧ loss q j
-- Every pair of permitted loss profiles has a permitted upper bound.
-- This does not follow merely from the two being individually feasible.
def Merge (P : A → Prop) (loss : A → K → Prop) :=
  ∀ a b, P a → P b → ∃ p, P p ∧ ∀ k, loss a k ∨ loss b k → loss p k

def FiniteMenu (K : Type) := ∃ ks : List K, ∀ i, i ∈ ks

theorem gather (merge : Merge P loss) (seed : ∃ a, P a)
    (each : ∀ k, ∃ p, P p ∧ loss p k) (ks : List K) :
    ∃ q, P q ∧ ∀ k, k ∈ ks → loss q k := by
  induction ks with
  | nil =>
    obtain ⟨p,h⟩ := seed
    exact ⟨p,h,fun _ impossible => by cases impossible⟩
  | cons k ks ih =>
    obtain ⟨q,ok,covers⟩ := ih
    obtain ⟨a,yes,hit⟩ := each k
    obtain ⟨p,good,add⟩ := merge a q yes ok
    refine ⟨p,good,?_⟩
    intro i member
    cases member with
    | head => exact add _ (.inl hit)
    | tail _ m => exact add _ (.inr (covers i m))

theorem protect (finite : FiniteMenu K) (floor : Floor P loss)
    (peer : Peer P loss) (merge : Merge P loss) : Safe P loss := by
  intro a yes k hit
  obtain ⟨ks,covers⟩ := finite
  obtain ⟨q,good,all⟩ := gather merge ⟨a,yes⟩ (fun i => peer k i ⟨a,yes,hit⟩) ks
  exact last_means floor (fun i => all i (covers i)) good

-- Audit with the very SAME losses and permissions, not a fitted relation.
theorem price (k : K) (finite : FiniteMenu K) :
    (Floor P loss ∧ Peer P loss ∧ Merge P loss) ↔ Safe P loss := by
  refine ⟨fun h => protect finite h.1 h.2.1 h.2.2,?_⟩
  intro safe
  refine ⟨fun a h => ⟨k,safe a h k⟩,?_,?_⟩
  · rintro i _ ⟨p,ok,h⟩
    exact False.elim (safe p ok i h)
  · intro a b ha hb
    exact ⟨a,ha,fun i h => h.elim id (fun x => False.elim (safe b hb i x))⟩

-- Independence tests. Two means of the same task. A true bit means lost.
abbrev Pair := Bool → Bool
def lost (a : Pair) (i : Bool) := a i = true
def single (i : Bool) : Pair := fun j => if i = j then true else false
def quota (a : Pair) := ∃ i, ¬ lost a i
def reserve (a : Pair) := ¬ lost a true
def openUse (_ : Pair) := True

theorem two : FiniteMenu Bool := by
  refine ⟨[false,true],?_⟩
  intro i; cases i
  · exact .head _
  · exact .tail _ (.head _)

theorem quota_test : Floor quota lost ∧ Peer quota lost ∧
    (∀ i, ∃ a, quota a ∧ lost a i) ∧ ¬ Merge quota lost := by
  have each : ∀ i, ∃ a, quota a ∧ lost a i := by
    intro i
    exact ⟨single i,⟨!i,by cases i <;> exact Bool.false_ne_true⟩,by cases i <;> rfl⟩
  have peer : Peer quota lost := fun _ j _ => each j
  have floor : Floor quota lost := fun _ ok => ok
  obtain ⟨p,good,h⟩ := each false
  exact ⟨floor,peer,each,fun m => protect two floor peer m p good false h⟩

theorem reserve_test : Floor reserve lost ∧ Merge reserve lost ∧ ¬ Peer reserve lost ∧
    reserve (single false) ∧ lost (single false) false := by
  have m : Merge reserve lost := by
    intro a b ha hb
    refine ⟨single false,Bool.false_ne_true,?_⟩
    intro i h
    cases i
    · rfl
    · exact False.elim (h.elim ha hb)
  have f : Floor reserve lost := fun _ ha => ⟨true,ha⟩
  exact ⟨f,m,fun p => protect two f p m (single false) Bool.false_ne_true false rfl,
    Bool.false_ne_true,rfl⟩

theorem blanket_test : Peer openUse lost ∧ Merge openUse lost ∧ ¬ Floor openUse lost :=
  ⟨fun _ _ _ => ⟨fun _ => true,trivial,rfl⟩,
   fun _ _ _ _ => ⟨fun _ => true,trivial,fun _ _ => rfl⟩,
   fun h => last_means h (p := fun _ => true) (fun _ => rfl) trivial⟩

-- Any finite prefix can disappear, but another channel always remains.
def prefixLoss (n k : Nat) := k < n

theorem endless : let ok := fun _ : Nat => True
    Floor ok prefixLoss ∧ Peer ok prefixLoss ∧ Merge ok prefixLoss ∧ ¬ Safe ok prefixLoss := by
  refine ⟨fun n _ => ⟨n,Nat.lt_irrefl n⟩,fun _ j _ => ⟨j+1,trivial,Nat.lt_succ_self j⟩,?_,
    fun safe => safe 1 trivial 0 (Nat.lt_succ_self 0)⟩
  intro a b _ _
  exact ⟨a + b,trivial,fun _ h => h.elim (fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right a b))
    (fun h => Nat.lt_of_lt_of_le h (Nat.le_add_left b a))⟩

-- A task can lapse. Both policies recognize exactly the same answer key,
-- and the respondent can answer before interruption, even in the rival.
def cut (p : Bool) (_ : Unit) := p = true
def due (p : Bool) := p = false
def delivers (p answer : Bool) := p = false ∧ answer = true

theorem lapse : (∀ p, due p → ∃ r, delivers p r) ∧
    (∀ p r, delivers p r → ∃ k, ¬ cut p k) ∧ due false ∧ ¬ due true ∧
    (∃ r, delivers false r) ∧ ¬ Floor (fun _ => True) cut := by
  refine ⟨fun _ h => ⟨true,h,rfl⟩,?_,rfl,fun bad => Bool.false_ne_true bad.symm,
    ⟨true,rfl,rfl⟩,fun h => last_means h (p := true) (fun _ => rfl) trivial⟩
  exact fun _ _ h => ⟨(),fun eq => Bool.false_ne_true (h.1.symm.trans eq)⟩
end Means
