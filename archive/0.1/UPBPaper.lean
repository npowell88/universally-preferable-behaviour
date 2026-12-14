/-!
# Universally Preferable Behaviour: a rule and five prohibitions

A reconstruction, not a claim of agreement about the premises. Lean 4.12.0.
Read `upb`, `five` and `verdicts` for the three conclusions. No imports.
-/
set_option autoImplicit false
namespace UPBPaper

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
abbrev GroundsTest := Facts → Bool
def ground (g : GroundsTest) (f : Facts) := g f = true

-- A ground concerns this particular intervention; a motive is not enough.
-- It is an input, not computed from permission. A10 restricts it only here.
def A10 (g : GroundsTest) := ∀ f : Facts, targeted f.act → ¬ ground g f

structure Intervention where
  -- Executing THIS act against the affected person invades their living tissue
  -- or directly disables an ongoing bodily function (not just a future plan).
  invadesTissue : Prop
  disablesBodilyFunction : Prop
  -- The affected person made the external object, not merely some input.
  madeAloneFromUnclaimedInputs : Prop
  competingAgreement : Prop
  transferred : Prop
  abandoned : Prop
  -- Compared with leaving it alone, the act deprives this maker of use.
  deprivesMakerOfUse : Prop
  validConsent : Prop
  independentGround : Prop

abbrev Policy := Intervention → Prop

def Basis (a : Intervention) := a.validConsent ∨ a.independentGround
def BodilyInterference (a : Intervention) := a.invadesTissue ∨ a.disablesBodilyFunction
def CleanRetainedProduct (a : Intervention) := a.madeAloneFromUnclaimedInputs ∧
  ¬ a.competingAgreement ∧ ¬ a.transferred ∧ ¬ a.abandoned

-- Giving direct bodily function protection even across the skin boundary is
-- a substantive interpretation of bodily integrity, not an anatomical theorem.
def Product (a : Intervention) := CleanRetainedProduct a ∧ a.deprivesMakerOfUse
def EitherCase (a : Intervention) := BodilyInterference a ∨ Product a

-- The taking deprives a sole maker of use, with no agreement, transfer
-- or abandonment. For the other kinds the modeled event invades tissue.
def parkedBike : Intervention := ⟨False, False, True, False, False, False, True, False, False⟩
def tissue : Intervention := { parkedBike with
  invadesTissue := True
  madeAloneFromUnclaimedInputs := False
  deprivesMakerOfUse := False }

def event (g : GroundsTest) (f : Facts) : Intervention :=
  let base := match f.act.kind with
    | .takingAnothersProperty => parkedBike
    | _ => tissue
  { base with validConsent := Valid (f.w .recipient), independentGround := ground g f }

/-- A6: a necessary condition only. No converse is assumed for arbitrary policies. -/
def A6 (p : Policy) := ∀ i, p i → EitherCase i → ¬ i.validConsent → i.independentGround

def possible (g : GroundsTest) (p : Policy) (a : Description) :=
  ∃ f : Facts, f.act = a ∧ p (event g f)

/-! ## 2. The argument for any policy satisfying A6 -/

private theorem inScope (g : GroundsTest) (f : Facts) : EitherCase (event g f) := by
  obtain ⟨⟨k,_,_,_⟩,_,_,_,_⟩ := f
  cases k with
  | takingAnothersProperty => exact .inr ⟨⟨trivial,id,id,id⟩,trivial⟩
  | _ => exact .inl (.inl trivial)

private theorem lacksConsent {f : Facts} (t : targeted f.act) : ¬ Valid (f.w .recipient) := by
  have missing := f.actual.1
  have capacity := f.actual.2
  rcases t with h | h | h | h | h
  · exact missing (h ▸ rfl)
  · exact missing (h ▸ rfl)
  · have child := capacity (h ▸ ⟨rfl,rfl⟩)
    exact fun valid => Bool.false_ne_true (child.symm.trans valid.2.2.2)
  · exact missing (h ▸ rfl)
  · exact missing (h ▸ rfl)

/-- For one description only the corresponding instance of A10 is needed. -/
theorem one {p : Policy} {g : GroundsTest} {a : Description}
    (h : A6 p) (scope : targeted a) (absence : ∀ f : Facts, f.act = a → ¬ ground g f) :
    ¬ possible g p a := by
  rintro ⟨f,rfl,yes⟩
  apply absence f rfl
  let i := event g f
  have hit := inScope g f
  have no : ¬ (event g f).validConsent := lacksConsent scope
  exact h i yes hit no

/-- No permitted realization of any of the five descriptions. -/
theorem five {p : Policy} {g : GroundsTest} (h : A6 p) (n : A10 g) :
    AllFive (fun a => ¬ possible g p a) := by
  have ban : ∀ a, targeted a → ¬ possible g p a := by
    intro a t
    apply one h t
    rintro f rfl
    exact n f t
  exact ⟨⟨ban _ (.inl rfl), ban _ (.inr (.inl rfl)), ban _ (.inr (.inr (.inl rfl))),
    ban _ (.inr (.inr (.inr (.inl rfl))))⟩, ban _ (.inr (.inr (.inr (.inr rfl))))⟩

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

namespace P4Standard
open Universal
variable {g : Arena} {R : Type}
structure Data (g : Arena) (R : Type) where
  imposed : g.Fact → R → Prop
  ground : g.Fact → R → Prop
def meets (d : Data g R) (x : g.Fact) (r : R) := d.imposed x r → d.ground x r
def safe (d : Data g R) : Standard g := fun s p => ∀ r, meets d (g.facts s p) r
def preserves (d : Data g R) (x y : g.Fact) := ∀ r, meets d y r → meets d x r
def better (d : Data g R) : Reason g := fun x y => preserves d x y ∧ ¬ preserves d y x
def report (J : Standard g) : Rule g := fun s a b =>
  match b with | true => May J s a | false => ¬ May J s a
end P4Standard

-- One recipient. Abstention (false) always satisfies the constraint.
-- The explicit ordering prefers strict inclusion of constraints met.
def dataOf (g : GroundsTest) : P4Standard.Data arena Unit :=
  ⟨fun x _ => x.2 = true ∧ ¬ Valid (x.1.w .recipient),fun x _ => ground g x.1⟩
abbrev std (g : GroundsTest) := P4Standard.safe (dataOf g)
abbrev code (g : GroundsTest) := P4Standard.report (std g)
abbrev comparison (g : GroundsTest) := P4Standard.better (dataOf g)

private theorem refrain (g : GroundsTest) (s : Scene) : std g s false :=
  fun _ hit => False.elim (Bool.false_ne_true hit.1)

-- Every question asks about one particular plan, not another plan of the same kind.
private theorem exerciseIff (g : GroundsTest) (s : Scene) (b : Bool) :
    Universal.May (std g) s b ↔ std g s b := by
  constructor
  · rintro ⟨_,ok,rfl⟩; exact ok
  · exact fun ok => ⟨b,ok,rfl⟩

/-- This particular rule uses consent OR an independent ground as sufficient too. -/
theorem permission (g : GroundsTest) (s : Scene) :
    code g s true true ↔ Basis (event g s.f) := by
  apply (exerciseIff g s true).trans
  constructor
  · intro ok
    have split : Valid (s.f.w .recipient) ∨ ¬ Valid (s.f.w .recipient) := by
      unfold Valid; exact Decidable.em _
    exact split.imp_right (fun no => ok () ⟨rfl,no⟩)
  · exact fun yes _ hit => yes.resolve_left hit.2

/-- For every grounds test the report is complete and meets rule-level UPB. -/
theorem upb (g : GroundsTest) : Universal.Complete (code g) ∧
    Universal.UPB (comparison g) (code g) := by
  constructor
  · intro s b
    cases b with
    | false => exact .inl ((exerciseIff _ _ _).mpr (refrain _ _))
    | true =>
      have split : Basis (event g s.f) ∨ ¬ Basis (event g s.f) := by
        change (Valid (s.f.w .recipient) ∨ g s.f = true) ∨ ¬ (Valid (s.f.w .recipient) ∨ g s.f = true)
        unfold Valid; exact Decidable.em _
      exact split.imp (permission g s).mpr (fun n y => n ((permission g s).mp y))
  · refine ⟨std g, fun s => ⟨false,refrain g s⟩, ?_, ⟨?_,?_⟩,
      ⟨fun _ _ yes => yes, fun _ _ no => no⟩⟩
    · rintro s a t b ⟨eq,rfl⟩
      apply (exerciseIff g s a).trans
      apply Iff.trans _ (exerciseIff g t a).symm
      change (∀ _ : Unit, a = true ∧ ¬ Valid (s.f.w .recipient) → ground g s.f) ↔
        (∀ _ : Unit, a = true ∧ ¬ Valid (t.f.w .recipient) → ground g t.f)
      rw [eq]
    · exact fun _ _ ok _ better => better.2 (fun r _ => ok r)
    · intro s p bad
      exact ⟨false, refrain g s, .one ⟨fun r _ => refrain g s r,
        fun reverse => bad (fun r => reverse r (refrain g s r))⟩⟩

/-- The UPB report itself explicitly prohibits each targeted intervention.
    First Boolean: performing rather than abstaining. Second: the verdict. -/
theorem verdicts {g : GroundsTest} (n : A10 g) :
    ∀ s : Scene, targeted s.f.act → code g s true false := by
  have basisRule : A6 Basis := by
    intro i yes _ no
    exact yes.resolve_left no
  intro s t grant
  exact one basisRule t (by rintro f e; exact n f (e ▸ t))
    ⟨s.f,rfl,(permission g s).mp grant⟩

end UPBPaper
