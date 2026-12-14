import Switch
import Criteria
set_option autoImplicit false
namespace Pursuit
open Liberty
-- Can a private taste justify enforcement AS a personal preference?
-- The first premise is the category condition, not a consequence of symmetry.
theorem category {D A : Type} {personal enforceable : D → Prop}
    {imposes licensedBy : A → D → Prop}
    (nonbinding : ∀ d, personal d → ¬ enforceable d)
    (meaning : ∀ a d, imposes a d → licensedBy a d → enforceable d)
    {a : A} {d : D} (taste : personal d) (act : imposes a d) : ¬ licensedBy a d :=
  fun h => nonbinding d taste (meaning a d act h)

-- One indivisible outcome. Refusal of the opposite setting is fixed, even
-- when a person has no positive wish to install their own setting.
abbrev Wish := Bool → Bool
inductive Move where
  | leave | invite (i : Bool) | decline (i : Bool) | alone (i : Bool)
  | agree | defend (use : Bool) | install (i : Bool) | falsify
open Move
-- Defense is a separate decision facing an already occurring attack.
-- 'agree' is a separate transaction by consent, not a disputed setting.
-- Policy input: factual wish profile, which moves to screen, and act.
inductive Mode where | closed | wish | openAccess
def screen (k : Mode) (w : Wish) (i : Bool) := match k with
  | .closed => false | .wish => w i | .openAccess => true
def test (k : Mode) (w : Wish) (a : Move) : Bool → Bool
  | false => match a with | falsify => false | _ => true
  | true => match a with | install i => screen k w i | _ => true
abbrev ok (k : Mode) (w : Wish) := admissible (test k w)
def roll : Move → Move
  | invite i => invite (!i) | decline i => decline (!i) | alone i => alone (!i)
  | install i => install (!i) | a => a
def rename (w : Wish) : Wish := fun i => w (!i)
def Pursue (P : Move → Prop) := ∀ i, P (invite i) ∧ P (decline i) ∧ P (alone i)
def NoOverrides (P : Move → Prop) := ∀ i, ¬ P (install i)
-- Relative to a fixed test family at a profile. Full includes Universal.UPB.
theorem checks (k : Mode) (w : Wish) : Full (test k w) ∧ Pursue (ok k w) ∧
    ok k w leave ∧ ok k w agree ∧ (∀ b, ok k w (defend b)) ∧ ¬ ok k w falsify :=
  ⟨all_four _ leave rfl,fun _ => ⟨rfl,rfl,rfl⟩,rfl,rfl,fun _ => rfl,fun h => by cases h⟩

theorem anonymous (k : Mode) (w : Wish) (m : Move) :
    key (test k (rename w)) (roll m) = key (test k w) m := by
  cases m with
  | install i => cases i <;> rfl
  | _ => rfl

def bothWant : Wish := fun _ => true
def only (i : Bool) : Wish := fun j => j == i
-- Same physical exercise, only one wish changes. No success entitlement.
theorem changes (i : Bool) : ok .wish bothWant (install i) ∧
    ¬ ok .wish (only (!i)) (install i) ∧ only (!i) (!i) = bothWant (!i) ∧
    ok .wish (only (!i)) (install (!i)) := by
  cases i <;> exact ⟨rfl,(fun h => by cases h),rfl,rfl⟩

-- The same actor can eat alone, request company, or compel the other.
-- For a refusal, measure the requester's own eating, not shared enjoyment.
def eat (accept force : Bool) := accept || force
def otherEffect (force : Bool) : Benefit.Trial Bool :=
  ⟨eat false, fun b => b = true,force⟩
def ownEffect : Benefit.Trial Bool := ⟨fun _ => true,fun b => b = false,true⟩
theorem iceCream : eat false false = false ∧ eat true false = true ∧
    ¬ Benefit.Imposes ownEffect ∧ ¬ Benefit.Imposes (otherEffect false) ∧
    Benefit.Imposes (otherEffect true) := by
  exact ⟨rfl,rfl,fun h => h.2.2 rfl,fun h => Bool.false_ne_true h.1,
    rfl,rfl,fun h => Bool.false_ne_true h.symm⟩

-- Embed both victories in the actual earlier switch. Distinct histories,
-- not distinct votes about a single history.
def realizes (m : Move) : Play := match m with
  | install i => solo i | _ => rest
def met (i : Bool) (a : Move) := wins (realizes a) i = true
theorem incompatible (m : Move) : met false m → met true m → False :=
  incomparable (realizes m)

theorem rival : Full (test .wish bothWant) ∧ Pursue (ok .wish bothWant) ∧
    (∀ i, Criteria.Optional (ok .wish bothWant) (install i) ∧
      met i (install i) ∧ Burden.Switch.may false (realizes (install i)) ∧
      Benefit.Imposes (Burden.Switch.effect i) ∧ ¬ Necessity.Joint scene (realizes (install i))) ∧
    (∃ a, ok .wish bothWant a ∧ ¬ met false a ∧ ¬ met true a) := by
  refine ⟨(checks _ _).1,(checks _ _).2.1,?_,leave,rfl,(fun h => by cases h),fun h => by cases h⟩
  intro i
  exact ⟨⟨rfl,leave,rfl,fun h => by cases h⟩,by cases i <;> rfl,
    (Burden.Switch.contest i).1,(Burden.Switch.intervention i).2.1,
    (Burden.Switch.intervention i).2.2.2⟩

theorem noTransfer : ¬ ∀ P : Move → Prop, Pursue P → ∀ i, P (install i) := by
  intro h
  have bad := h (ok .closed bothWant) (checks _ _).2.1 false
  cases bad

def independent (k : Mode) := ∀ w v i, ok k w (install i) ↔ ok k v (install i)
theorem baseline : independent .closed ∧ independent .openAccess ∧
    NoOverrides (ok .closed bothWant) ∧ (∀ i, ok .openAccess bothWant (install i)) :=
  ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,(fun _ h => by cases h),fun _ => rfl⟩

-- A demand is binding only if all binding demands can be met together.
-- This proof does not suppose the grant is binding.
def feasible (D : Bool → Prop) := ∃ a, ∀ i, D i → met i a
def warrant (P : Move → Prop) (D : Bool → Prop) := ∀ i, P (install i) → D i
theorem noTitle {D : Bool → Prop} (equal : D false ↔ D true) (live : feasible D) :
    ∀ i, ¬ D i := by
  obtain ⟨a,h⟩ := live
  intro i d
  cases i
  · exact incompatible a (h false d) (h true (equal.mp d))
  · exact incompatible a (h false (equal.mpr d)) (h true d)

theorem price (P : Move → Prop) {D : Bool → Prop} (equal : D false ↔ D true)
    (live : feasible D) : warrant P D ↔ NoOverrides P := by
  exact ⟨fun h i g => noTitle equal live i (h i g),fun h i g => (h i g).elim⟩

-- Changing neither the approval of personal aims nor the rule on them is
-- enough if an independent permission is left open by the code.
theorem noPersonalLicense :
    let D : Bool → Prop := fun _ => False
    feasible D ∧ (∀ i, ¬ D i) ∧ Full (test .openAccess bothWant) ∧
    independent .openAccess ∧ ¬ warrant (ok .openAccess bothWant) D :=
  ⟨⟨leave,fun _ h => h.elim⟩,fun _ h => h,(checks _ _).1,baseline.2.1,fun h => h false rfl⟩
end Pursuit
