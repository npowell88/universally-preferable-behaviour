import Direct
/-!
Section 6. Reconstruction, not a transcription of the author's premises.
See PAPER.md [1], the seven categories, the first test §§3–4, the murder
and theft tests. No use of Covers, five, a plan ranking or a premise about acquiring title.
-/
set_option autoImplicit false
namespace Book
open Direct Direct.Universal

-- One lighter, two parties. Before the move the holder refuses the taking.
-- A completed move changes possession. Title is a separate input.
inductive Person where | bob | doug
structure Lighter where
  owner : Person
  holder : Person

def Steals (before : Lighter) (after who : Person) :=
  who ≠ before.owner ∧ who ≠ before.holder ∧ after = who

def Simultaneous (x : Lighter) := ∃ after, ∀ who, Steals x after who

theorem not_simultaneous (x : Lighter) : ¬ Simultaneous x := by
  rintro ⟨after,h⟩
  exact (h x.owner).1 rfl

def start : Lighter := ⟨.bob,.bob⟩
def held : Lighter := ⟨.bob,.doug⟩

-- Changing just the title changes the classification of taking it back.
theorem recovery : Steals start .doug .doug ∧ held.holder ≠ Person.bob ∧
    ¬ Steals held .bob .bob ∧ Steals ⟨.doug,.doug⟩ .bob .bob :=
  ⟨⟨(fun h => nomatch h),(fun h => nomatch h),rfl⟩,(fun h => nomatch h),
    (fun h => h.1 rfl),⟨(fun h => nomatch h),(fun h => nomatch h),rfl⟩⟩

-- A theory endorsing a right to retain cannot deny that very right on
-- identical grounds. Equal standing is NOT equality of actual titles.
theorem property_conflict {permit : Prop} {right : Person → Prop}
    (asserts : permit → right .doug) (denies : permit → ¬ right .bob)
    (equalGrounds : right .doug → right .bob) : ¬ permit :=
  fun p => denies p (equalGrounds (asserts p))

-- Stronger than wanting possession: permission creates a protected claim
-- against repossession. Even without equality, this conflicts with access.
theorem no_protected_access {may : Lighter → Person → Prop}
    (access : ∀ x p, p ≠ x.holder → may x p)
    (protect : may start .doug → ¬ may held .bob) : False :=
  protect (access start .doug (fun h => nomatch h))
    (access held .bob (fun h => nomatch h))

-- A universal positive command must work even for a solitary person.
-- We need a different victim, not a claim about the timing of two deaths.
def OtherVictim (population : Type) := ∀ p : population, ∃ q : population, q ≠ p

theorem island : ¬ OtherVictim Unit := by
  intro h
  obtain ⟨q,n⟩ := h ()
  cases q
  exact n rfl

-- At this level we track only whether performance and omission are allowed.
-- The five middle categories differ in other respects not modeled here.
inductive Grade where
  | good | aestheticPlus | personalPlus | neutral | personalMinus | aestheticMinus | evil

def Middle : Grade → Prop
  | .good | .evil => False
  | _ => True

def Fits (P : Bool → Prop) : Grade → Prop
  | .good => P true ∧ ¬ P false
  | .evil => P false ∧ ¬ P true
  | _ => P true ∧ P false

-- 'possible' is a necessary feasibility test for an unconditional command.
-- 'imposed' concerns an initiation, not every act of force or every refusal.
def Classification (P : Bool → Prop) (possible imposed : Prop) :=
  ∃ g, Fits P g ∧ (g = .good → possible) ∧ (Middle g → ¬ imposed)

-- Unpack the disputed 'may' step. If a permitted initiation imposes an
-- outcome, it must count as justified enforcement. On the absolute reading
-- used here, such enforcement cannot be merely optional for the initiator.
-- Neither implication is a theorem of equal treatment. Not about defense.
theorem from_absolute {P : Bool → Prop} {possible imposed justified : Prop}
    {g : Grade} (fit : Fits P g) (good : g = .good → possible)
    (license : P true → imposed → justified) (absolute : justified → ¬ P false) :
    Classification P possible imposed := by
  refine ⟨g,fit,good,?_⟩
  intro m i
  cases g with
  | good | evil => exact False.elim m
  | _ => exact absolute (license fit.1 i) fit.2

theorem eliminate {g : Grade} {possible imposed : Prop}
    (good : g = .good → possible) (middle : Middle g → ¬ imposed)
    (fails : ¬ possible) (force : imposed) : g = .evil := by
  cases g with
  | evil => rfl
  | good => exact False.elim (fails (good rfl))
  | _ => exact False.elim (middle trivial force)

-- Since Fits already gives an actual alternative, Live is unnecessary here.
theorem verdict {J : Standard arena} {s : Scene} {possible imposed : Prop}
    (rated : Classification (J s) possible imposed)
    (fails : ¬ possible) (force : imposed) : Duty J s := by
  obtain ⟨g,fit,good,middle⟩ := rated
  have eq := eliminate good middle fails force
  subst g
  refine ⟨fit.1,?_⟩
  intro b h
  cases b with
  | false => rfl
  | true => exact False.elim (fit.2 h)

-- The book's two tests as necessary conditions on the positive category.
-- Applying these examples to a grade requires the unconditional reading.
def Feasible (a : Description) :=
  (a = theft → Simultaneous start) ∧ (a = murder → OtherVictim Unit)

def Pair (a : Description) := a = theft ∨ a = murder

theorem pair_fails {a : Description} (p : Pair a) : ¬ Feasible a := by
  intro f
  cases p with
  | inl e => exact not_simultaneous start (f.1 e)
  | inr e => exact island (f.2 e)

-- No general consent premise: state exactly which cases are impositions.
theorem theft_and_murder {J : Standard arena} {I : Scene → Prop}
    (rated : ∀ s : Scene, Pair s.f.act → Classification (J s) (Feasible s.f.act) (I s))
    (facts : ∀ s : Scene, Pair s.f.act → I s) :
    (∀ s : Scene, s.f.act = theft → Duty J s) ∧
    (∀ s : Scene, s.f.act = murder → Duty J s) := by
  have ban (s : Scene) (p : Pair s.f.act) :=
    verdict (J := J) (s := s) (rated s p) (pair_fails p) (facts s p)
  exact ⟨fun s e => ban s (.inl e),fun s e => ban s (.inr e)⟩

-- A separate extension to the five: use the paper's shared authorization
-- test for GOOD only. Counting all invalid decisions as imposed in scope
-- goes beyond explicit opposition and must be defended separately.
theorem five_by_elimination {J : Standard arena} {I : Scene → Prop}
    (rated : ∀ s : Scene, targeted s.f.act → Classification (J s) (Share s.f.act) (I s))
    (facts : ∀ s : Scene, targeted s.f.act → I s) :
    AllFive (fun a => ∀ s : Scene, s.f.act = a → Duty J s) := by
  apply cases_of_target
  rintro _ t s rfl
  exact verdict (rated s t) (blocked _ t).2 (facts s t)

end Book
