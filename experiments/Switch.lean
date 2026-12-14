import Burden
import Liberty
import Distinction
set_option autoImplicit false
namespace Burden.Switch
open Challenge Liberty
-- Opposite settings on one switch, each already refused by the other.
-- The paid field is irrelevant. One press installs, simultaneous presses cancel.
def filter (guarded : Bool) (p : Play) : Bool → Bool
  | false => p.honest
  | true => !(guarded && (wins p false || wins p true))
abbrev v : Votes Play := fun i => key (filter i)
def may (i : Bool) (p : Play) := v i p = true
def fake : Play := ⟨false,false,false,false⟩

theorem policies (i : Bool) : Full (filter i) ∧ extendsEvidence v (v i) ∧
    may i rest ∧ may i resist ∧ ¬ may i fake ∧ (∀ p, v i (mirror p) = v i p) := by
  have safe : may i rest := by cases i <;> rfl
  refine ⟨all_four _ _ safe,honors _ _,safe,by cases i <;> rfl,?_,?_⟩
  · intro h; cases i <;> cases h
  · rintro ⟨l,r,_,_⟩; cases l <;> cases r <;> cases i <;> rfl

theorem open_rule (p : Play) : may false p ↔ allowed false p := by
  rfl

theorem shared : Recheck (common v) ∧ Coherent (common v) ∧ Weight (common v) ∧
    Shared (common v) ∧ settled v rest true ∧ settled v fake false := by
  obtain ⟨a,b,c⟩ := protocol v
  have yes : settled v rest true := fun i => (policies i).2.2.1
  exact ⟨a,b,c,correction a b c ((backed _ false _ _).mpr yes),yes,by intro i; cases i <;> rfl⟩

-- Vary only the pressing person's operation. Result is whether that setting wins.
def change (r x : Bool) : Play := if r then ⟨false,x,true,true⟩ else ⟨x,false,true,true⟩
def effect (r : Bool) : Benefit.Trial Bool :=
  ⟨fun x => wins (change r x) r,fun installed => installed = true,true⟩

theorem intervention (r : Bool) : change r true = solo r ∧ Benefit.Imposes (effect r) ∧
    conflict (solo r) ∧ ¬ Necessity.Joint scene (solo r) := by
  have d : true ≠ false := fun h => Bool.false_ne_true h.symm
  cases r
  · exact ⟨rfl,⟨rfl,rfl,d⟩,.inl rfl,(realized _).2⟩
  · exact ⟨rfl,⟨rfl,rfl,d⟩,.inr rfl,(realized _).2⟩

theorem contest (r : Bool) : may false (solo r) ∧ ¬ may true (solo r) ∧
    (∀ u x, ¬ Backed (common v) u (solo r) x) ∧
    (∀ talk, responsible v (solo r) talk → ∀ u, talk u = none) := by
  have opp : v false (solo r) ≠ v true (solo r) := by cases r <;> intro e <;> cases e
  exact ⟨by cases r <;> rfl,(by cases r <;> intro h <;> cases h),disputed v _ opp⟩

-- Even granting a support norm for every statement made, conduct can vary.
theorem joint_countermodel :
    (Recheck (common v) ∧ Coherent (common v) ∧ Weight (common v) ∧ Shared (common v)) ∧
    (∀ i, Full (filter i) ∧ extendsEvidence v (v i)) ∧
    (∀ r, Benefit.Imposes (effect r) ∧ responsible v (solo r) (fun _ => none) ∧
      may false (solo r) ∧ ¬ may true (solo r) ∧ ¬ settled v (solo r) true) ∧
    ¬ requiresCase conflict (may false) (fun p => settled v p true) := by
  refine ⟨⟨shared.1,shared.2.1,shared.2.2.1,shared.2.2.2.1⟩,
    fun i => ⟨(policies i).1,(policies i).2.1⟩,
    fun r => ⟨(intervention r).2.1,silent _ _,(contest r).1,(contest r).2.1,
      fun a => (contest r).2.1 (a true)⟩,?_⟩
  intro h
  exact (contest false).2.1 (h _ (intervention false).2.2.1 (contest false).1 true)

-- If support instead means a correct answer about ONE specified code,
-- every answer can be settled; the permissive rule still admits both victories.
theorem full_answers :
    let c := panel (v false) true
    Recheck c ∧ Coherent c ∧ Weight c ∧ Shared c ∧
    (∀ u p, Backed c u p true ↔ may false p) ∧
    (∀ r, may false (solo r) ∧ Benefit.Imposes (effect r)) := by
  obtain ⟨a,b,d⟩ := panels (v false) true
  exact ⟨a,b,weighted _,correction a b (weighted _) (d false rest),
    fun _ _ => ⟨fun h => h.elim fun _ e => e.symm,fun h => ⟨(),h.symm⟩⟩,
    fun r => ⟨(contest r).1,(intervention r).2.1⟩⟩

-- Check the entire menu, including dishonest reports, not just two examples.
theorem conduct_price (P : Play → Prop) :
    requiresCase conflict P (fun q => settled v q true) ↔ ∀ q, conflict q → ¬ P q := by
  constructor
  · intro h q c ok
    have yes := h q c ok true
    have f := (both (filter true) q).mp yes true
    change (!(true && (wins q false || wins q true))) = true at f
    rcases c with a|a
    · rw [a] at f; cases f
    · rw [a] at f; cases e : wins q false <;> rw [e] at f <;> cases f
  · exact fun no p i ok => (no p i ok).elim

-- A third policy can validate a completed opposed change on a different
-- independent test (receipt of a fee); this is not a defense of that test.
theorem fee_control (r : Bool) : Full (check true) ∧ allowed true (solo r true) ∧
    ¬ allowed true (solo r false) ∧ conflict (solo r true) := by
  exact ⟨all_four _ rest rfl,by cases r <;> rfl,(by cases r <;> intro h <;> cases h),
    (intervention r).2.2.1⟩
theorem safer (r : Bool) : safe may rest ∧ dominates may rest (solo r) ∧
    may false (solo r) ∧ ¬ may true (solo r) := by
  have h : safe may rest := fun i => (policies i).2.2.1
  exact ⟨h,less_risk _ _ _ h ⟨true,(contest r).2.1⟩,(contest r).1,(contest r).2.1⟩
end Burden.Switch
