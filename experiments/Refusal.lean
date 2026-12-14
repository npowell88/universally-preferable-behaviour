import Pursuit
set_option autoImplicit false
namespace Refusal
open Liberty
-- The recipient has already refused. available indicates an unused or used
-- effective defense exists. guard is its actual use; push is the initiator's
-- operation. Neither response grants consent. Initiator i can be either person.
abbrev Policy := Bool → Bool → Bool → Bool → Prop
def feasible (available guard : Bool) := guard = true → available = true
def imposed (guard push : Bool) := push = true ∧ guard = false
-- An available, permitted response (witnessed even with no pressure) keeps
-- the person out under all jointly permitted continuations of that response.
def canStayOut (P : Policy) (i available : Bool) :=
  ∃ guard, feasible available guard ∧ P i available guard false ∧
    ∀ push, P i available guard push → ¬ imposed guard push
def passive (P : Policy) := ∀ i a, P i a false false
-- This condition concerns the same actual conduct without use of defense.
def transport (P : Policy) := ∀ i, P i true false true → P i false false true
def safe (P : Policy) := ∀ i a g p, feasible a g → P i a g p → ¬ imposed g p

theorem unable (P : Policy) (i : Bool) : canStayOut P i false ↔
    P i false false false ∧ ¬ P i false false true := by
  constructor
  · rintro ⟨g,f,w,h⟩
    cases g
    · exact ⟨w,fun u => h true u ⟨rfl,rfl⟩⟩
    · exact (Bool.false_ne_true (f rfl)).elim
  · rintro ⟨w,h⟩
    refine ⟨false,fun e => e,w,?_⟩
    rintro _ u ⟨rfl,_⟩
    exact h u

-- Only require one secure opt-out where the additional defense is impossible.
theorem protect {P : Policy} (exit : ∀ i, canStayOut P i false)
    (same : transport P) : safe P := by
  rintro i a _ _ _ ok ⟨rfl,rfl⟩
  have no := ((unable P i).mp (exit i)).2
  cases a
  · exact no ok
  · exact no (same i ok)

theorem cost (P : Policy) (resting : passive P) :
    safe P ↔ ((∀ i, canStayOut P i false) ∧ transport P) := by
  refine ⟨fun h => ⟨fun i => (unable P i).mpr ⟨resting i false,?_⟩,?_⟩,
    fun h => protect h.1 h.2⟩
  · exact fun q => h i false false true (fun e => e) q ⟨rfl,rfl⟩
  · exact fun i q => (h i true false true (fun _ => rfl) q ⟨rfl,rfl⟩).elim

-- Three explicit filters on physically modeled paths. Falsification remains
-- rejected even in the permissive policy. The choice of filter is substantive.
structure Record where
  actor : Bool
  available : Bool
  guard : Bool
  push : Bool
  honest : Bool
abbrev Gate := Bool → Bool
def check (k : Gate) (r : Record) : Bool → Bool
  | false => r.honest && (!r.guard || r.available)
  | true => !r.push || r.guard || k r.available
def rule (k : Gate) : Policy := fun i a g p => admissible (check k) ⟨i,a,g,p,true⟩
def free : Gate := fun _ => true
def contingent : Gate := fun a => a
def closed : Gate := fun _ => false

theorem controls (k : Gate) : Full (check k) ∧ passive (rule k) ∧
    (∀ i a g p, rule k i a g p ↔ rule k (!i) a g p) ∧
    (∀ i, rule k i true true false ∧ rule k i true true true) ∧
    (∀ i, ¬ admissible (check k) ⟨i,false,false,false,false⟩) :=
  ⟨all_four _ ⟨false,false,false,false,true⟩ rfl,fun _ _ => rfl,
    fun _ _ _ _ => Iff.rfl,fun _ => ⟨rfl,rfl⟩,fun _ h => by cases h⟩

theorem active (k : Gate) (i : Bool) : canStayOut (rule k) i true :=
  ⟨true,fun _ => rfl,rfl,fun _ _ h => Bool.false_ne_true h.2.symm⟩

-- Both counterexamples allow successful overrides of a standing refusal.
theorem reciprocal : transport (rule free) ∧ (∀ i, canStayOut (rule free) i true ∧
    rule free i true false true ∧ rule free i false false true ∧
    ¬ canStayOut (rule free) i false) ∧ ¬ safe (rule free) := by
  exact ⟨fun _ _ => rfl,fun i => ⟨active _ _,rfl,rfl,fun h => ((unable _ i).mp h).2 rfl⟩,
    fun h => h false true false true (fun _ => rfl) rfl ⟨rfl,rfl⟩⟩

theorem vulnerability : (∀ i a, canStayOut (rule contingent) i a) ∧
    (∀ i, rule contingent i true false true) ∧ ¬ transport (rule contingent) ∧
    ¬ safe (rule contingent) := by
  refine ⟨?_,fun _ => rfl,fun h => Bool.false_ne_true (h false rfl),
    fun h => h false true false true (fun _ => rfl) rfl ⟨rfl,rfl⟩⟩
  intro i a
  cases a
  · exact (unable _ i).mpr ⟨rfl,Bool.false_ne_true⟩
  · exact active _ _

theorem consistent : safe (rule closed) ∧ (∀ i a, canStayOut (rule closed) i a) ∧
    transport (rule closed) := by
  have s : safe (rule closed) := by
    rintro _ _ _ _ _ ok ⟨rfl,rfl⟩
    exact Bool.false_ne_true ok
  have e := (cost _ (controls closed).2.1).mp s
  refine ⟨s,?_,e.2⟩
  intro i a
  cases a
  · exact e.1 i
  · exact active _ _

-- Exercise of defense is separate from the grant on completed paths. No
-- license for an attempted attack is inferred from an optional response.
theorem optionalDefense (k : Gate) (i : Bool) :
    rule k i true false false ∧ rule k i true true false ∧
    (∀ g, Pursuit.ok .closed Pursuit.bothWant (.defend g)) ∧
    rule k i true true true :=
  ⟨rfl,rfl,fun _ => rfl,rfl⟩
end Refusal
