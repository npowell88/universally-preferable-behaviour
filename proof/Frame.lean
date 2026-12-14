/-!
# Descriptive inputs and abstract rule test
Reused verbatim from UPBPaper.lean (5871f6b), lines 10–57, 153–231.
No intervention policy, ranking, or verdict is imported. Kind names have
narrow readings: bodily invasion, or depriving the sole maker of retained
use of a product of unclaimed inputs (no competing agreement, transfer or
abandonment). These readings are stipulated, not a theory of property.
-/
set_option autoImplicit false
namespace Direct
/-! ## 1. Cases, consent and scope -/
inductive Role where | initiator | recipient
inductive Kind where | premeditatedKilling | sexualContact | takingAnothersProperty | bodilyForce
inductive Context where | initiated | defense | emergency
inductive Parties where | unspecified | adultInitiatorChildRecipient
inductive ConsentFact where | open | noValidConsent
structure Description where
  kind : Kind
  context : Context
  parties : Parties
  recipientFact : ConsentFact

structure Decision where
  assent : Bool
  free : Bool
  informed : Bool
  capable : Bool

def Valid (d : Decision) : Prop :=
  d.assent = true ∧ d.free = true ∧ d.informed = true ∧ d.capable = true
abbrev World := Role → Decision

-- These are constraints on possible realizations, not moral conclusions.
-- A child cannot give valid sexual consent to an adult. That SPECIFIC capacity
-- restriction is explicit, not inferred from silence or lack of resistance.
-- The role's apparent assent is unconstrained by the capacity restriction.
def Realizes (a : Description) (w : World) : Prop :=
  (a.recipientFact = .noValidConsent → ¬ Valid (w .recipient)) ∧
  ((a.kind = .sexualContact ∧ a.parties = .adultInitiatorChildRecipient) →
      (w .recipient).capable = false)

def murder : Description := ⟨.premeditatedKilling, .initiated, .unspecified, .noValidConsent⟩
def rape : Description := ⟨.sexualContact, .initiated, .unspecified, .noValidConsent⟩
def childSexualAbuse : Description := ⟨.sexualContact, .initiated, .adultInitiatorChildRecipient, .open⟩
def assault : Description := ⟨.bodilyForce, .initiated, .unspecified, .noValidConsent⟩
def theft : Description := ⟨.takingAnothersProperty, .initiated, .unspecified, .noValidConsent⟩

def targeted (a : Description) := a = murder ∨ a = rape ∨ a = childSexualAbuse ∨
  a = assault ∨ a = theft
def Four (ban : Description → Prop) := ban murder ∧ ban rape ∧ ban childSexualAbuse ∧ ban assault
def AllFive (ban : Description → Prop) := Four ban ∧ ban theft

structure Facts where
  act : Description
  w : World
  actual : Realizes act w
  savesResources : Bool
  stopsCurrentAttack : Bool


/-! ## 3. P4 (preferability) and the rule-level test

A rule reports whether a plan is permitted. The test asks for a nonempty,
uniform standard with no better alternative to an accepted plan and a finite
improvement to an accepted plan for each rejection. It does not name any act.
-/
namespace Universal
structure Arena where
  Case : Type
  Question : Type
  Plan : Case → Type
  Fact : Type
  facts : (s : Case) → Plan s → Fact
  occurs : (s : Case) → Question → Plan s → Prop
  like : Case → Question → Case → Question → Prop

-- true: an explicit permission. false: an explicit prohibition. Silence
-- is neither; a raw rule can even assert both. A duty bans its omission.
abbrev Rule (g : Arena) := g.Case → g.Question → Bool → Prop
abbrev Standard (g : Arena) := (s : g.Case) → g.Plan s → Prop
abbrev Reason (g : Arena) := g.Fact → g.Fact → Prop
variable {g : Arena}

def May (J : Standard g) (s : g.Case) (a : g.Question) :=
  ∃ p, J s p ∧ g.occurs s a p

def Honors (J : Standard g) (R : Rule g) :=
  (∀ s a, R s a true → May J s a) ∧ (∀ s a, R s a false → ¬ May J s a)

def Uniform (J : Standard g) :=
  ∀ s a t b, g.like s a t b → (May J s a ↔ May J t b)

def Live (J : Standard g) := ∀ s, ∃ p, J s p
-- B x y means there is a decisive objective reason for x rather than y.
-- Only descriptive facts are available to B. Which facts count, and whether
-- B really is such a reason relation, require independent justification.
def Step (B : Reason g) (s : g.Case) (x y : g.Plan s) :=
  B (g.facts s x) (g.facts s y)

def Stable (B : Reason g) : Standard g := fun s p => ∀ q, ¬ Step B s q p

-- Nonempty path of decisive improvements starting at the second plan.
inductive Improves {P : Type} (b : P → P → Prop) : P → P → Prop where
  | one {x y} : b x y → Improves b x y
  | more {x y z} : b y z → Improves b x y → Improves b x z

-- Our normative target: a live, uniform public standard. Accepted plans
-- are undefeated; every rejected plan has a finite correction to an accepted
-- plan. Neither consent nor any particular prohibition occurs in this test.
def Grounded (B : Reason g) (J : Standard g) :=
  (∀ s p, J s p → Stable B s p) ∧
  (∀ s p, ¬ J s p → ∃ q, J s q ∧ Improves (Step B s) q p)

def UPB (B : Reason g) (R : Rule g) :=
  ∃ J, Live J ∧ Uniform J ∧ Grounded B J ∧ Honors J R
def Complete (R : Rule g) := ∀ s a, R s a true ∨ R s a false
end Universal

-- Only the factual record and the choice enter the comparison. The names,
-- group, wish and allegation may change without changing that record.
inductive Person where | bob | alice | carol
structure PartiesOf (A : Type) where
  actor : A
  affected : A
  distinct : actor ≠ affected
structure Scene where
  f : Facts
  people : PartiesOf Person
  group : Bool
  wants : Bool
  alleges : Bool
def arena : Universal.Arena where
  Case := Scene
  Question := Bool
  Plan := fun _ => Bool
  Fact := Facts × Bool
  facts := fun s b => (s.f,b)
  occurs := fun _ q b => b = q
  like := fun s a t b => s.f = t.f ∧ a = b

end Direct
