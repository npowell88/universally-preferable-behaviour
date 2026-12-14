/- A challenge concerns one question. The warrant is not assumed to be a
   moral truth, an actual desire, or an unconditional demand for a reply. -/
set_option autoImplicit false
namespace Challenge
variable {Person Q E : Type}
structure Procedure (Person Q E : Type) where
  accepts : Person → Q → Bool → E → Prop
  ranks : Person → Q → Bool → Bool → Prop

def Backed (c : Procedure Person Q E) (r : Person) (q : Q) (x : Bool) :=
  ∃ e, c.accepts r q x e

def Recheck (c : Procedure Person Q E) :=
  ∀ r s q x e, c.accepts r q x e → Backed c s q x

def Coherent (c : Procedure Person Q E) :=
  ∀ r q x y, Backed c r q x → Backed c r q y → x = y

-- A local norm of answering when competing replies differ in support.
def Weight (c : Procedure Person Q E) :=
  ∀ r q x y, Backed c r q x → ¬ Backed c r q y →
    c.ranks r q x y ∧ ¬ c.ranks r q y x

def Shared (c : Procedure Person Q E) :=
  ∃ q x y, x ≠ y ∧ ∀ r, c.ranks r q x y ∧ ¬ c.ranks r q y x

variable {c : Procedure Person Q E} {r : Person} {q : Q} {x : Bool}

theorem others (check : Recheck c) (h : Backed c r q x) (s : Person) :
    Backed c s q x := h.elim (check r s q x)

theorem same_question (check : Recheck c) (consistent : Coherent c)
    (h : Backed c r q x) (s : Person) :
    Backed c s q x ∧ ¬ Backed c s q (!x) := by
  have a := others check h s
  refine ⟨a,fun b => ?_⟩
  have eq := consistent s q x (!x) a b
  cases x <;> cases eq

-- No obligation to answer and no claims about questions other than q.
theorem correction (check : Recheck c) (consistent : Coherent c)
    (weight : Weight c) (h : Backed c r q x) : Shared c := by
  refine ⟨q,x,!x,by cases x <;> decide,fun s => ?_⟩
  have a := same_question check consistent h s
  exact weight s q x (!x) a.1 a.2

theorem performative (check : Recheck c) (consistent : Coherent c)
    (weight : Weight c) (h : Backed c r q x) (deny : ¬ Shared c) : False :=
  deny (correction check consistent weight h)

-- Moving from respondent to subject requires a *different* premise.
def Transport (c : Procedure Person Q E) (like : Q → Q → Prop) :=
  ∀ r q t x e, like q t → c.accepts r q x e → Backed c r t x

theorem self_application {like : Q → Q → Prop} (transfer : Transport c like)
    (check : Recheck c) (consistent : Coherent c) (h : Backed c r q x)
    {selfCase : Q} (same : like q selfCase) (speaker : Person) :
    Backed c speaker selfCase x ∧ ¬ Backed c speaker selfCase (!x) :=
  same_question check consistent (h.elim (transfer r q selfCase x · same)) speaker

end Challenge
