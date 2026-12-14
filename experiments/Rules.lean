import Frame
import Ride
set_option autoImplicit false
namespace Benefit.Policy
open Direct Direct.Universal

-- Only this module introduces permission. 'due' denotes an outstanding
-- responsibility by hypothesis. Its origin is not inferred from a request.
structure Case where
  facts : Background
  people : PartiesOf Person

def g : Arena where
  Case := Case
  Question := Plan
  Plan := fun _ => Plan
  Fact := Background × Plan
  facts := fun s p => (s.facts,p)
  occurs := fun _ q p => p = q
  like := fun s a t b => s.facts = t.facts ∧ a = b

def perform (s : Background) (a : Plan) := s.due = true → a.lift = true

def ok (protect : Bool) (s : Background) (a : Plan) :=
  perform s a ∧ (protect = true → ¬ impose s a)

def code (b : Bool) : Standard g := fun s a => ok b s.facts a
def rank (b : Bool) : Reason g := fun x y => ok b x.1 x.2 ∧ ¬ ok b y.1 y.2

def report (b : Bool) : Rule g := fun s a v =>
  if v then code b s a else ¬ code b s a

theorem safe (b : Bool) (s : Case) : code b s drive :=
  ⟨fun _ => rfl,fun _ h => Bool.false_ne_true ((loss_test _ _).mp h).1⟩

theorem exercise (b : Bool) (s : Case) (a : Plan) : May (g := g) (code b) s a ↔ code b s a := by
  constructor
  · rintro ⟨p,h,rfl⟩; exact h
  · exact fun h => ⟨a,h,rfl⟩

theorem passes (b : Bool) : UPB (rank b) (report b) ∧ Complete (report b) := by
  constructor
  · refine ⟨code b,fun s => ⟨drive,safe b s⟩,?_,⟨?_,?_⟩,?_,?_⟩
    · rintro s a t x ⟨eq,rfl⟩
      apply (exercise b s a).trans
      apply Iff.trans _ (exercise b t a).symm
      change ok b s.facts a ↔ ok b t.facts a
      rw [eq]
    · exact fun _ _ h _ step => step.2 h
    · exact fun s _ bad => ⟨drive,safe b s,.one ⟨safe b s,bad⟩⟩
    · exact fun s a h => (exercise b s a).mpr h
    · exact fun s a h yes => h ((exercise b s a).mp yes)
  · intro s a
    have d : ok b s.facts a ∨ ¬ ok b s.facts a := by
      unfold ok perform
      unfold impose Imposes test travel
      exact Decidable.em _
    exact d

def caseOf (f : Background) : Case := ⟨f,⟨.bob,.alice,by intro h; cases h⟩⟩
def dueCase := {ordinary with due := true}

theorem duty_control (b : Bool) :
    code b (caseOf ordinary) decline ∧ ¬ code b (caseOf dueCase) decline ∧
    miss dueCase decline ∧ ¬ impose dueCase decline ∧ code b (caseOf dueCase) drive :=
  ⟨⟨fun e => (Bool.false_ne_true e).elim,fun _ => four_cases.1.2⟩,
   fun h => Bool.false_ne_true (h.1 rfl),⟨rfl,rfl⟩,four_cases.1.2,safe b _⟩

theorem conflict :
    (∀ b, UPB (rank b) (report b) ∧ Complete (report b)) ∧
    (∀ b, report b (caseOf ordinary) decline true ∧ report b (caseOf dueCase) decline false) ∧
    impose ordinary obstruct ∧ report true (caseOf ordinary) obstruct false ∧
    report false (caseOf ordinary) obstruct true :=
  ⟨passes,fun b => ⟨(duty_control b).1,(duty_control b).2.1⟩,four_cases.2.1.2,
    fun h => h.2 rfl four_cases.2.1.2,⟨fun h => (Bool.false_ne_true h).elim,
    fun h => (Bool.false_ne_true h).elim⟩⟩

-- A substantive comparison for arbitrary standards, not part of the
-- descriptive result. Hold the actor's decision about giving a lift fixed.
def dropCancel (a : Plan) : Plan := {a with cancel := false}

def Decisive (B : Reason g) := ∀ (s : Background) (a : Plan), impose s a →
    B (s,dropCancel a) (s,a)

theorem sufficient {B : Reason g} {J : Standard g} (h : Grounded B J) (d : Decisive B)
    (s : Case) (a : Plan) (i : impose s.facts a) : ¬ J s a :=
  fun grant => h.1 s a grant (dropCancel a) (d _ _ i)

-- A ban need not specifically rank
-- decline above obstruct if a lift is due. The all-plans implication fails.
theorem no_converse :
    (∀ s : Case, ∀ a : Plan, impose s.facts a → ¬ code true s a) ∧
    Grounded (rank true) (code true) ∧ ¬ Decisive (rank true) := by
  refine ⟨fun _ _ i h => h.2 rfl i,⟨?_,?_⟩,?_⟩
  · exact fun _ _ h _ step => step.2 h
  · exact fun s _ bad => ⟨drive,safe true s,.one ⟨safe true s,bad⟩⟩
  · intro d
    exact (duty_control true).2.1 (d dueCase obstruct four_cases.2.1.2).1
end Benefit.Policy
