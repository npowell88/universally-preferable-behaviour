/-! Publication entry point. No imports from the demand or consent arguments.
    The affected party has standing in the case under review. The alternative
    histories are compared at the same time. true = perform, false = refrain. -/
set_option autoImplicit false
namespace Imposition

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

-- One profile, both roles, the same event. The prospective actor can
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

variable {X : Type} {F : X → Event} {P : X → Bool → Prop}
-- The moral premise. A permission must cover that particular exercise;
-- being able to refrain cannot be its witness. Not a test of all wishes.
def Test (f : X → Event) (p : X → Bool → Prop) :=
  ∀ x, Scope (f x) → p x true → Share (f x)

def Opposed (e : Event) := Scope e ∧ e.stance = some false

theorem exclude (test : Test F P) (x : X) (facts : Opposed (F x)) : ¬ P x true :=
  fun grant => (share_iff _).mp (test x facts.1 grant) facts.2

theorem duty (test : Test F P) (x : X) (facts : Opposed (F x))
    (live : ∃ b, P x b) : P x false ∧ ∀ b, P x b → b = false := by
  have only : ∀ b, P x b → b = false := by
    intro b h
    cases b with
    | false => rfl
    | true => exact False.elim (exclude test x facts h)
  obtain ⟨b,h⟩ := live
  exact ⟨(only b h) ▸ h,only⟩

-- Converse for the entire domain, not just the bicycle example.
theorem price (f : X → Event) (p : X → Bool → Prop) :
    Test f p ↔ ∀ x, Opposed (f x) → ¬ p x true :=
  ⟨fun test => exclude test,
   fun ban x scope yes => (share_iff _).mpr (fun no => ban x ⟨scope,no⟩ yes)⟩
end Imposition
