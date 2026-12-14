import Correction
set_option autoImplicit false
namespace Burden
open Challenge
variable {Q : Type}
-- Two candidate verdicts, not the two speakers' personal opinions.
abbrev Votes (A : Type) := Bool → A → Bool
def settled (v : Votes Q) (q : Q) (x : Bool) := ∀ i, v i q = x

def common (v : Votes Q) : Procedure Bool Q Unit :=
  ⟨fun _ q x _ => settled v q x,
   fun _ q x y => settled v q x ∧ ¬ settled v q y⟩

theorem backed (v : Votes Q) (u : Bool) (q : Q) (x : Bool) :
    Backed (common v) u q x ↔ settled v q x :=
  ⟨fun h => h.elim (fun _ e => e),fun h => ⟨(),h⟩⟩

theorem protocol (v : Votes Q) : Recheck (common v) ∧ Coherent (common v) ∧ Weight (common v) := by
  refine ⟨fun _ _ _ _ e h => ⟨e,h⟩,?_,?_⟩
  · intro u q x y a b
    exact (((backed v u q x).mp a) false).symm.trans (((backed v u q y).mp b) false)
  · intro u q x y a b
    have no := fun h => b ((backed v u q y).mpr h)
    exact ⟨⟨(backed v u q x).mp a,no⟩,fun h => no h.1⟩

-- Responsible categorical speech has a support requirement, here granted
-- as a norm; it is not part of the definition of giving an answer.
def responsible (v : Votes Q) (q : Q) (talk : Bool → Option Bool) :=
  ∀ u x, talk u = some x → Backed (common v) u q x

theorem silent (v : Votes Q) (q : Q) : responsible v q (fun _ => none) := by
  intro _ _ e; cases e

theorem claimant (v : Votes Q) (q : Q) (talk : Bool → Option Bool)
    (ok : responsible v q talk) (u : Bool) (x : Bool) (said : talk u = some x) :
    ∀ r, Backed (common v) r q x ∧ ¬ Backed (common v) r q (!x) :=
  same_question (protocol v).1 (protocol v).2.1 (ok u x said)

theorem disputed (v : Votes Q) (q : Q) (opp : v false q ≠ v true q) :
    (∀ u x, ¬ Backed (common v) u q x) ∧
    (∀ talk, responsible v q talk → ∀ u, talk u = none) := by
  have n : ∀ u x, ¬ Backed (common v) u q x := by
    intro u x h
    have s := (backed v u q x).mp h
    exact opp ((s false).trans (s true).symm)
  refine ⟨n,?_⟩
  intro talk ok u
  cases e : talk u with
  | none => rfl
  | some x => exact (n u x (ok u x e)).elim

def extendsEvidence (v : Votes Q) (p : Q → Bool) := ∀ q x, settled v q x → p q = x

theorem honors (v : Votes Q) (i : Bool) : extendsEvidence v (v i) := fun _ _ s => s i

-- A speech-to-action route that would work. The first premise is extra.
def requiresCase (I P S : Q → Prop) := ∀ q, I q → P q → S q

theorem via_expression (v : Votes Q) (I P : Q → Prop)
    (expression : ∀ q, I q → P q → ∃ talk, responsible v q talk ∧ ∃ u, talk u = some true) :
    requiresCase I P (fun q => settled v q true) := by
  intro q i p
  obtain ⟨talk,ok,u,e⟩ := expression q i p
  exact (backed v u q true).mp (ok _ _ e)

-- If the hypothetical speaker can be supplied at will, audit the reverse.
theorem expression_cost (v : Votes Q) (I P : Q → Prop) :
    (∀ q, I q → P q → ∃ talk, responsible v q talk ∧ ∃ u, talk u = some true) ↔
    requiresCase I P (fun q => settled v q true) := by
  refine ⟨via_expression v I P,?_⟩
  intro h q i p
  refine ⟨fun _ => some true,?_,false,rfl⟩
  intro u x e
  cases e
  exact (backed v u q true).mpr (h q i p)

-- A stronger requirement: the selected option must outrank not doing it.
-- Stability excludes strict superiority over an independently permitted option.
theorem optional {A : Type} (perm : A → Prop) (better : A → A → Prop)
    (stable : ∀ a, perm a → ∀ b, ¬ better b a) (act stop : A)
    (canStop : perm stop) (priority : perm act → better act stop) : ¬ perm act :=
  fun ok => stable stop canStop act (priority ok)
-- Comparative risk of violating a candidate code, not frequency or harm.
-- x dominates y if x is safe wherever y is, and safe somewhere y is not.
def safe {K : Type} (C : K → Q → Prop) (x : Q) := ∀ k, C k x
def dominates {K : Type} (C : K → Q → Prop) (x y : Q) :=
  (∀ k, C k y → C k x) ∧ ∃ k, C k x ∧ ¬ C k y

theorem less_risk {K : Type} (C : K → Q → Prop) (x y : Q) (all : safe C x)
    (one : ∃ k, ¬ C k y) : dominates C x y := by
  obtain ⟨k,n⟩ := one
  exact ⟨fun i _ => all i,k,all k,n⟩

theorem risk_price {K : Type} (C : K → Q → Prop) (P : Q → Prop)
    (live : ∃ x, safe C x) (dec : ∀ k y, C k y ∨ ¬ C k y) :
    (∀ y, P y → ∀ x, ¬ dominates C x y) ↔ (∀ y, P y → safe C y) := by
  obtain ⟨x,ok⟩ := live
  constructor
  · intro h y py k
    exact (dec k y).resolve_right (fun n => h y py x (less_risk C x y ok ⟨k,n⟩))
  · rintro h y py _ ⟨_,k,_,n⟩
    exact n (h y py k)
end Burden
