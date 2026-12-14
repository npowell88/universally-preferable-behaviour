import SharedTests
set_option autoImplicit false
namespace Alternatives
open Burden
variable {A I : Type}
-- The type A lists the feasible plans in ONE fixed situation. 'clear'
-- marks a plan free of the contested burden. No permission in the data.
def tests (clear : A → Prop) (F : I → A → Prop) : Option I → A → Prop
  | none => clear
  | some i => F i

def matchesAll (F : I → A → Prop) (x y : A) := ∀ i, F i y → F i x

def undominated (T : I → A → Prop) (y : A) := ∀ x, ¬ dominates T x y

theorem comparison (clear : A → Prop) (F : I → A → Prop) {x y : A}
    (ok : clear x) (bad : ¬ clear y) :
    dominates (tests clear F) x y ↔ matchesAll F x y := by
  constructor
  · exact fun d i => d.1 (some i)
  · intro h
    refine ⟨?_,none,ok,bad⟩
    intro i; cases i with
    | none => exact fun _ => ok
    | some i => exact h i

theorem challenge (clear : A → Prop) (F : I → A → Prop) (P : A → Prop)
    (stable : ∀ a, P a → undominated (tests clear F) a) {y : A}
    (permit : P y) (bad : ¬ clear y) : ∀ x, clear x → ¬ matchesAll F x y :=
  fun x h m => stable y permit x ((comparison clear F h bad).mpr m)

-- A constructive witness needs a search/splitting hypothesis.
theorem lost_reason (clear : A → Prop) (F : I → A → Prop) (P : A → Prop)
    (stable : ∀ a, P a → undominated (tests clear F) a) {y : A}
    (permit : P y) (bad : ¬ clear y)
    (search : ∀ x, matchesAll F x y ∨ ∃ i, F i y ∧ ¬ F i x) :
    ∀ x, clear x → ∃ i, F i y ∧ ¬ F i x :=
  fun x h => (search x).resolve_left (challenge clear F P stable permit bad x h)

-- Exact cost for the comparison against clear alternatives alone.
theorem cost (clear : A → Prop) (F : I → A → Prop) (P : A → Prop) :
    (∀ y, P y → ¬ clear y → ∀ x, clear x → ¬ dominates (tests clear F) x y) ↔
    (∀ y, P y → ¬ clear y → ∀ x, clear x → ¬ matchesAll F x y) := by
  exact ⟨fun g y p n x h m => g y p n x h ((comparison _ _ h n).mpr m),
    fun g y p n x h d => g y p n x h ((comparison _ _ h n).mp d)⟩

-- If the only unfinished issue is a single duty, a clean substitute for
-- the contested method can win even where doing nothing cannot.
inductive Plan where | wait | ask | override | alternative
open Plan

def clearPlan : Plan → Prop := fun p => p ≠ override
-- 'ask' is just a request, not an assumption of agreement. The alternative
-- is a genuinely available separate route, not the refused contribution.
def delivers (available : Bool) (_ : Unit) (p : Plan) :=
  p = override ∨ (p = alternative ∧ available = true)

theorem substitution :
    let T := tests clearPlan (delivers true)
    dominates T alternative override ∧ dominates T alternative wait ∧
    ¬ dominates T wait override ∧ ¬ dominates T ask override ∧ undominated T alternative := by
  have h : safe (tests clearPlan (delivers true)) alternative := by
    intro i; cases i with
    | none => exact fun e => nomatch e
    | some => exact .inr ⟨rfl,rfl⟩
  exact ⟨less_risk _ _ _ h ⟨none,fun n => n rfl⟩,
    less_risk _ _ _ h ⟨some (),fun z => z.elim (fun e => nomatch e) (fun e => nomatch e.1)⟩,
    fun d => (d.1 (some ()) (.inl rfl)).elim (fun e => nomatch e) (fun e => nomatch e.1),
    fun d => (d.1 (some ()) (.inl rfl)).elim (fun e => nomatch e) (fun e => nomatch e.1),
    fun _ ⟨_,i,_,n⟩ => n (h i)⟩

theorem tradeoff :
    let T := tests clearPlan (delivers false)
    undominated T override ∧ undominated T wait ∧ undominated T ask := by
  have single : ∀ p, delivers false () p → p = override :=
    fun _ h => h.resolve_right (fun e => Bool.false_ne_true e.2)
  have other : ∀ p, clearPlan p → undominated (tests clearPlan (delivers false)) p := by
    rintro p ok x ⟨incl,i,yes,no⟩
    cases i with
    | none => exact no ok
    | some => exact incl none ok (single x yes)
  refine ⟨?_,other wait (fun e => nomatch e),other ask (fun e => nomatch e)⟩
  rintro x ⟨incl,i,yes,no⟩
  have e := single x (incl (some ()) (.inl rfl))
  subst x; exact no yes

-- Two separate substitutes need not yield one adequate replacement.
def goals (i : Bool) (p : Plan) := p = override ∨ p = (if i then wait else alternative)

theorem scattered :
    (∀ i, ∃ x, clearPlan x ∧ goals i x) ∧
    ¬ (∃ x, clearPlan x ∧ matchesAll goals x override) ∧
    undominated (tests clearPlan goals) override := by
  have only : ∀ x, matchesAll goals x override → x = override := by
    intro x m
    rcases m true (.inl rfl) with h|h
    · exact h
    rcases m false (.inl rfl) with k|k
    · exact k
    · exact nomatch h.symm.trans k
  refine ⟨?_,fun ⟨x,h,m⟩ => h (only x m),?_⟩
  · intro i; cases i
    · exact ⟨alternative,(fun e => nomatch e),.inr rfl⟩
    · exact ⟨wait,(fun e => nomatch e),.inr rfl⟩
  · rintro x ⟨incl,i,yes,no⟩
    have h := only x (fun j => incl (some j))
    subst x; exact no yes
end Alternatives
