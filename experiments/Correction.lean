import Preference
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

-- Construct a procedure for a candidate verdict table. Nothing here
-- makes that table true. The rank switch isolates the normative step.
def panel (key : Q → Bool) (useWeight : Bool) : Procedure Bool Q Unit :=
  ⟨fun _ t b _ => b = key t,
   fun _ t b a => useWeight = true ∧ b = key t ∧ a ≠ key t⟩

theorem panels (k : Q → Bool) (z : Bool) : Recheck (panel k z) ∧
    Coherent (panel k z) ∧ ∀ u t, Backed (panel k z) u t (k t) := by
  refine ⟨fun _ _ _ _ e h => ⟨e,h⟩, ?_,fun _ _ => ⟨(),rfl⟩⟩
  rintro _ _ _ _ ⟨_,h⟩ ⟨_,g⟩
  exact Eq.trans h (Eq.symm g)

theorem weighted (k : Q → Bool) : Weight (panel k true) := by
  rintro _ _ _ _ ⟨_,good⟩ bad
  exact ⟨⟨rfl,good,fun y => bad ⟨(),y⟩⟩,fun h => bad ⟨(),h.2.1⟩⟩

theorem unranked : ∃ p : Procedure Bool Unit Unit, Recheck p ∧ Coherent p ∧
    Backed p true () true ∧ ¬ Shared p ∧ ¬ Weight p := by
  let k : Unit → Bool := fun _ => true
  obtain ⟨re,co,ok⟩ := panels k false
  have n : ¬ Shared (panel k false) := by
    rintro ⟨_,_,_,_,all⟩
    exact Bool.false_ne_true (all false).1.1
  exact ⟨_,re,co,ok true (),n,fun w => n (correction re co w (ok true ()))⟩

theorem favoritism : ∃ p : Procedure Bool Bool Unit, Recheck p ∧ Coherent p ∧ Weight p ∧
    (∀ r, Backed p r true true ∧ Backed p r false false) ∧
    ¬ Transport p (fun _ _ => True) := by
  obtain ⟨re,co,ok⟩ := panels (fun b : Bool => b) true
  refine ⟨_,re,co,weighted _,fun u => ⟨ok u true,ok u false⟩,fun t => ?_⟩
  have h := (self_application t re co (ok true false) (selfCase := true) trivial true).2
  exact h (ok true true)

-- A supported answer can fail relative to a separately specified target.
theorem fallible : ∃ (p : Procedure Bool Unit Unit) (truth : Unit → Bool),
    Recheck p ∧ Coherent p ∧ Weight p ∧ Backed p true () true ∧ truth () ≠ true := by
  obtain ⟨re,co,ok⟩ := panels (fun _ : Unit => true) true
  exact ⟨_,fun _ => false,re,co,weighted _,ok true (),Bool.false_ne_true⟩

-- Hold the whole correction protocol fixed; a duty to carry out every
-- prescribed action would be additional. This is not just a choice of
-- an arbitrary unsupported statement: the key is the prior full verdict.
theorem open_permits :
    let p := panel (Trial.answer false) true
    Recheck p ∧ Coherent p ∧ Weight p ∧ Shared p ∧
    Trial.Passes false ∧ (∀ u a, Backed p u a true ↔ Trial.valid false a) ∧
    ¬ Necessity.Covers Trial.frame (Trial.valid false) := by
  obtain ⟨re,co,ok⟩ := panels (Trial.answer false) true
  exact ⟨re,co,weighted _,correction re co (weighted _) (ok false .theft),Trial.passes false,
    fun _ _ => ⟨fun h => h.elim fun _ e => e.symm,fun h => ⟨(),h.symm⟩⟩,
    fun h => Trial.profile.2.1 (h .theft rfl)⟩
end Challenge
