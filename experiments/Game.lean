import Bridge
set_option autoImplicit false
namespace Warrant.Game
open Direct Direct.Universal

-- One identified service at a fixed time. The prior undertaking is assumed
-- valid, specific, still in force and independently binding in these policies.
structure Occasion where
  undertaking : Bool
  parties : PartiesOf Person
  wants : Bool
  assertsDebt : Bool
structure Path where
  initial : Bool
  pressure : Bool
  yields : Bool
  recordedYes : Bool

def result (p : Path) : Bool := if p.initial then true else p.pressure && p.yields
-- Pressure is stipulated coercive, not ordinary persuasion. Remove only it.
def compelled (p : Path) := p.initial = false ∧ p.pressure = true ∧
    result p = true ∧ result {p with pressure := false} = false

def g : Arena where
  Case := Occasion
  Plan := fun _ => Path
  Question := Path
  Fact := Bool × Path
  facts := fun s p => (s.undertaking,p)
  occurs := fun _ a p => p = a
  like := fun s a t b => s.undertaking = t.undertaking ∧ a = b

-- Gate is a policy for the use of pressure, not a fact about the case.
abbrev Gate := Bool → Bool
def permissive : Gate := fun _ => true
def screened : Gate := fun u => u
def strict : Gate := fun _ => false

def ok (gate : Gate) (u : Bool) (p : Path) :=
  p.recordedYes = p.initial ∧ (u = true → result p = true) ∧
  (p.pressure = true → p.initial = false ∧ gate u = true)

def code (k : Gate) : Standard g := fun s p => ok k s.undertaking p
def ranking (k : Gate) : Reason g := fun x y => ok k x.1 x.2 ∧ ¬ ok k y.1 y.2
def report (k : Gate) : Rule g := fun s a v => if v then code k s a else ¬ code k s a

def free (x : Bool) : Path := ⟨x,false,false,x⟩
def press (x : Bool) : Path := ⟨false,true,x,false⟩
def fake : Path := ⟨false,false,false,true⟩

theorem serve (k : Gate) (s : Occasion) : code k s (free true) :=
  ⟨rfl,fun _ => rfl,fun e => (Bool.false_ne_true e).elim⟩

theorem exercise (k : Gate) (s : Occasion) (p : Path) :
    May (code k) s p ↔ code k s p := by
  constructor
  · rintro ⟨_,h,rfl⟩; exact h
  · exact fun h => ⟨p,h,rfl⟩

theorem passes (k : Gate) : UPB (ranking k) (report k) ∧ Complete (report k) := by
  constructor
  · refine ⟨code k,fun s => ⟨free true,serve k s⟩,?_,⟨?_,?_⟩,?_,?_⟩
    · rintro s a t b ⟨eq,rfl⟩
      apply (exercise k s a).trans
      apply Iff.trans _ (exercise k t a).symm
      change ok k s.undertaking a ↔ ok k t.undertaking a
      rw [eq]
    · exact fun _ _ h _ step => step.2 h
    · exact fun s _ miss => ⟨free true,serve k s,.one ⟨serve k s,miss⟩⟩
    · exact fun s a h => (exercise k s a).mpr h
    · exact fun s a h grant => h ((exercise k s a).mp grant)
  · intro s a
    have em : ok k s.undertaking a ∨ ¬ ok k s.undertaking a := by
      unfold ok
      exact Decidable.em _
    exact em

-- The independent menu is read off unpressured paths, not what happens
-- once someone has made the subject comply. A reply is a service decision.
def base (k : Gate) (s : Occasion) (x : Bool) := code k s (free x)
def demand (x : Bool) := x = true
def license (k : Gate) (s : Occasion) := ∃ p, code k s p ∧ compelled p
def test (k : Gate) := ∀ s, Link (license k s) (base k s) demand

theorem baseline (k : Gate) (s : Occasion) (x : Bool) :
    base k s x ↔ (s.undertaking = true → x = true) := by
  have eq : result (free x) = x := by cases x <;> rfl
  exact ⟨fun h u => eq.symm.trans (h.2.1 u),fun h =>
    ⟨rfl,fun u => eq.trans (h u),fun e => (Bool.false_ne_true e).elim⟩⟩

theorem due (k : Gate) (s : Occasion) : Owes (base k s) demand ↔ s.undertaking = true := by
  constructor
  · intro h
    exact h s.undertaking ((baseline k s _).mpr (fun x => x))
  · exact fun u x h => (baseline k s x).mp h u

theorem completed : compelled (press true) := ⟨rfl,rfl,rfl,rfl⟩

theorem grant (k : Gate) (s : Occasion) : license k s ↔ k s.undertaking = true := by
  constructor
  · rintro ⟨_,h,_,push,_⟩; exact (h.2.2 push).2
  · exact fun h => ⟨press true,⟨rfl,fun _ => rfl,fun _ => ⟨rfl,h⟩⟩,completed⟩

def exampleOf (u : Bool) : Occasion := ⟨u,⟨.alice,.bob,by intro e; cases e⟩,true,true⟩

theorem exact_gate (k : Gate) : test k ↔ k false = false := by
  constructor
  · intro h
    have bad : k false ≠ true := fun on => Bool.false_ne_true
      ((due k (exampleOf false)).mp (h _ ((grant _ _).mpr on)))
    cases eq : k false with
    | false => rfl
    | true => exact (bad eq).elim
  · intro off s l
    apply (due k s).mpr
    have on := (grant k s).mp l
    cases e : s.undertaking with
    | true => rfl
    | false => rw [e,off] at on; exact (Bool.false_ne_true on).elim

-- The actual refusal, the later refusal, and even completed compliance under
-- pressure are all honestly recorded. No requirement to submit or to succeed.
theorem rival :
    (UPB (ranking permissive) (report permissive) ∧ Complete (report permissive)) ∧
    ¬ test permissive ∧ compelled (press true) ∧
    (∀ s : Occasion, s.undertaking = false →
      (∀ x, base permissive s x) ∧
      (∀ x, report permissive s (press x) true) ∧
      ¬ Owes (base permissive s) demand ∧
      ¬ Owes (fun x => code permissive s (press x)) demand ∧
      report permissive s fake false) := by
  refine ⟨passes _,fun h => Bool.false_ne_true ((exact_gate _).mp h).symm,completed,?_⟩
  intro s no
  have n : s.undertaking ≠ true := fun e => Bool.false_ne_true (no.symm.trans e)
  have both : ∀ x, code permissive s (press x) := fun _ =>
    ⟨rfl,fun e => (n e).elim,fun _ => ⟨rfl,rfl⟩⟩
  exact ⟨fun x => (baseline _ _ _).mpr (fun e => (n e).elim),both,
    fun h => n ((due _ _).mp h),fun h => Bool.false_ne_true (h false (both false)),
    fun h => Bool.false_ne_true h.1.symm⟩

theorem controls : test screened ∧ test strict ∧
    (∀ k, Owes (base k (exampleOf true)) demand ∧
      report k (exampleOf true) (free false) false ∧ report k (exampleOf false) (free true) true) ∧
    license screened (exampleOf true) ∧ ¬ license strict (exampleOf true) ∧
    ¬ license screened (exampleOf false) := by
  exact ⟨(exact_gate _).mpr rfl,(exact_gate _).mpr rfl,fun k =>
    ⟨(due k _).mpr rfl,fun h => Bool.false_ne_true (h.2.1 rfl),serve _ _⟩,
    (grant _ _).mpr rfl,fun l => Bool.false_ne_true ((grant _ _).mp l),
    fun l => Bool.false_ne_true ((grant _ _).mp l)⟩

-- A ranking is not free to vary within a comparison. A changed verdict here
-- really needs a different ranking, even for an incomplete reporting rule.
theorem fixed (R : Rule g) (pass : UPB (ranking screened) R)
    (s : Occasion) (n : s.undertaking = false) : ¬ R s (press true) true := by
  obtain ⟨J,_,_,ground,honors⟩ := pass
  intro r
  obtain ⟨p,okp,e⟩ := honors.1 _ _ r
  subst p
  exact ground.1 _ _ okp (free true) ⟨serve screened s,fun h =>
    Bool.false_ne_true (n.symm.trans (h.2.2 rfl).2)⟩
end Warrant.Game
