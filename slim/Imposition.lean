/-! Publication entry point. No imports from the demand or consent arguments.
    The affected party has standing in the case under review. The alternative
    histories are compared at the same time. true = perform, false = refrain. -/
set_option autoImplicit false
namespace Imposition

-- The standing premise selects whose option and stance to record before constructing an Event.
-- The case classifies the act as initiated or not. Neither field states a moral verdict.
structure Event where
  initiated : Bool
  available : Bool → Bool
  -- Standing will about this act: some false = opposed, none = unsettled.
  stance : Option Bool

-- A lost option, not just a frustrated wish. Neither permission nor
-- recipient conduct figures in this descriptive comparison.
def Loss (e : Event) := e.available false = true ∧ e.available true = false
def Scope (e : Event) := e.initiated = true ∧ Loss e
inductive Role where | actor | affected

-- Joint willability: one profile for both roles in the same event. The actor can
-- choose to act. An unsettled stance can be completed, not a fixed refusal.
def Share (e : Event) := ∃ w : Role → Bool,
  (∀ b, e.stance = some b → w .affected = b) ∧ ∀ r, w r = true

theorem share_iff (e : Event) : Share e ↔ e.stance ≠ some false := by
  constructor
  · rintro ⟨w,fix,both⟩ no
    exact Bool.false_ne_true ((fix false no).symm.trans (both .affected))
  · intro h
    refine ⟨fun _ => true,?_,fun _ => rfl⟩
    intro b eq
    cases b with
    | false => exact False.elim (h eq)
    | true => rfl

-- Intermediate result only. No rule, loss or moral judgment is involved.
theorem no_share {e : Event} (no : e.stance = some false) : ¬ Share e :=
  fun together => (share_iff e).mp together no

-- Exactly which events fail? Still no standard or permission in the statement.
theorem no_share_iff (e : Event) : ¬ Share e ↔ e.stance = some false := by
  refine ⟨fun h => ?_, no_share⟩
  cases Decidable.em (e.stance = some false) with
  | inl no => exact no
  | inr other => exact False.elim (h ((share_iff e).mpr other))

variable {X : Type} {F : X → Event} {P : X → Bool → Prop}
-- The joint willingness test is a hypothesis, not a consequence of defining Share.
-- The permission concerns this particular exercise; refraining cannot witness it.
def Test (f : X → Event) (p : X → Bool → Prop) :=
  ∀ x, Scope (f x) → p x true → Share (f x)

def Opposed (e : Event) := Scope e ∧ e.stance = some false

-- The test concerns each permitted initiation in scope, not every disappointment.
theorem exclude_of_no_share (test : Test F P) (x : X)
    (scope : Scope (F x)) (blocked : ¬ Share (F x)) : ¬ P x true :=
  fun grant => blocked (test x scope grant)

theorem exclude (test : Test F P) (x : X) (facts : Opposed (F x)) : ¬ P x true :=
  exclude_of_no_share test x facts.1 (no_share facts.2)

-- Only here do we require a way to comply: at least one plan must be permitted.
theorem duty_of_exclusion (x : X) (excluded : ¬ P x true)
    (live : ∃ b, P x b) : P x false ∧ ∀ b, P x b → b = false := by
  have only : ∀ b, P x b → b = false := by
    intro b h
    cases b with
    | false => rfl
    | true => exact False.elim (excluded h)
  obtain ⟨b,h⟩ := live
  exact ⟨(only b h) ▸ h,only⟩

theorem duty (test : Test F P) (x : X) (facts : Opposed (F x))
    (live : ∃ b, P x b) : P x false ∧ ∀ b, P x b → b = false :=
  duty_of_exclusion x (exclude test x facts) live

-- Converse for the entire domain, not just the bicycle example.
theorem price (f : X → Event) (p : X → Bool → Prop) :
    Test f p ↔ ∀ x, Opposed (f x) → ¬ p x true :=
  ⟨fun test => exclude test,
   fun ban x scope yes => (share_iff _).mpr (fun no => ban x ⟨scope,no⟩ yes)⟩
end Imposition
