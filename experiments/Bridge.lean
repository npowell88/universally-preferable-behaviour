import Frame
set_option autoImplicit false
namespace Warrant
open Direct.Universal

-- Fix the addressee, the occasion and the content of the demand. P is
-- the menu without pressure; D is a condition on the addressee's replies.
variable {X : Type}
def Owes (P D : X → Prop) := ∀ x, P x → D x
def Link (license : Prop) (P D : X → Prop) := license → Owes P D

theorem refusal {P D : X → Prop} {L : Prop} (h : Link L P D)
    (x : X) (available : P x) (contrary : ¬ D x) : ¬ L :=
  fun l => contrary (h l x available)

-- The ordinary price is exactly protection wherever a contrary reply is open.
theorem price (P D : X → Prop) (L : Prop) (d : ∀ x, D x ∨ ¬ D x) :
    Link L P D ↔ ((∃ x, P x ∧ ¬ D x) → ¬ L) := by
  constructor
  · rintro h ⟨x,p,n⟩; exact refusal h x p n
  · intro h l x p
    rcases d x with yes|no
    · exact yes
    · exact (h ⟨x,p,no⟩ l).elim

-- Permission of the act, entitlement to a response, and the temporal
-- exclusion of newly created duties are distinct hypotheses.
theorem via_claim {L : Prop} {before after D : X → Prop}
    (claim : L → Owes after D) (retained : ∀ x, before x → after x) :
    Link L before D := fun l x ok => claim l x (retained x ok)

theorem new_order :
    let free := fun _ : Bool => True
    let yes := fun x : Bool => x = true
    (True → Owes yes yes) ∧ ¬ Link True free yes :=
  ⟨fun _ _ h => h,fun h => Bool.false_ne_true (h trivial false trivial)⟩

theorem invented {P A B : X → Prop} (live : ∃ x, P x)
    (equal : Owes P A ↔ Owes P B) (clash : ∀ x, A x → B x → False) :
    ¬ Owes P A ∧ ¬ Owes P B := by
  obtain ⟨x,h⟩ := live
  exact ⟨fun a => clash x (a x h) (equal.mp a x h),
    fun b => clash x (equal.mpr b x h) (b x h)⟩

-- Try deriving Link from P4 by treating pressure as correction of an error.
-- Every way to decline the demand must have an improvement *in the original menu*.
variable {g : Arena} {B : Reason g} {J : Standard g}
def Corrects (b : Reason g) (s : g.Case) (D : g.Plan s → Prop) :=
  ∀ x, ¬ D x → ∃ y, Step b s y x

theorem first_step {P : Type} {b : P → P → Prop} {x y : P}
    (p : Improves b y x) : ∃ z, b z x := by
  cases p with
  | one h => exact ⟨_,h⟩
  | more h _ => exact ⟨_,h⟩

theorem correction_price (ground : Grounded B J) (s : g.Case)
    (D : g.Plan s → Prop) (d : ∀ x, D x ∨ ¬ D x) :
    Corrects B s D ↔ Owes (J s) D := by
  constructor
  · intro h x hx
    rcases d x with yes|no
    · exact yes
    · obtain ⟨y,step⟩ := h x no
      exact (ground.1 s x hx y step).elim
  · intro due x n
    obtain ⟨_,_,path⟩ := ground.2 s x (fun ok => n (due x ok))
    exact first_step path

theorem correction_link (ground : Grounded B J) (s : g.Case)
    (D : g.Plan s → Prop) (d : ∀ x, D x ∨ ¬ D x) (L : Prop) :
    (L → Corrects B s D) ↔ Link L (J s) D :=
  ⟨fun h l => (correction_price ground s D d).mp (h l),
   fun h l => (correction_price ground s D d).mpr (h l)⟩

-- A duty to do one of two things is not a duty to do the selected one.
inductive Reply where | first | second | neither
def met (x : Reply) := x = .first ∨ x = .second
theorem specific : Owes met met ∧ ¬ Owes met (fun x => x = .first) ∧ ¬ met .neither := by
  refine ⟨fun _ h => h,fun h => ?_,?_⟩
  · cases h .second (.inr rfl)
  · rintro (h|h) <;> cases h
end Warrant
