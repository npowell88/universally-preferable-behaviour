/- Standalone conditional proof. The labels describe proposed interventions,
   not verdicts. Standing, context and decision facts are supplied by the case. -/
set_option autoImplicit false
namespace Slim

structure Decision where
  assent : Bool
  free : Bool
  informed : Bool
  capable : Bool

def Valid (d : Decision) :=
  d.assent = true ∧ d.free = true ∧ d.informed = true ∧ d.capable = true

inductive Choice where
  | ownUse | decline | gift | trade | keepPromise | associate | leave | abstain
inductive Intrusion where
  | attack | take | forcedLabor | deceptiveTaking | coercion
inductive Kind where
  | premeditatedKilling | sexualContact | adultChildContact
  | intrusion (i : Intrusion)
  | blockChoice (c : Choice)
  | blockDefense (against : Intrusion)

-- The first five descriptions use killing, sexual contact, adult-child contact,
-- attack (assault) and taking (theft). No inference from a label alone.
def Evidence (k : Kind) (d : Decision) : Prop :=
  match k with
  | .adultChildContact => d.capable = false
  | .intrusion .forcedLabor | .intrusion .coercion => d.free = false
  | .intrusion .deceptiveTaking => d.informed = false
  | .blockChoice _ | .blockDefense _ => d.assent = false
  | _ => ¬ Valid d

theorem invalid {k : Kind} {d : Decision} (e : Evidence k d) : ¬ Valid d := by
  intro v
  obtain ⟨a,f,i,c⟩ := v
  cases k with
  | premeditatedKilling | sexualContact => exact e ⟨a,f,i,c⟩
  | adultChildContact => exact Bool.false_ne_true (e.symm.trans c)
  | blockChoice _ | blockDefense _ => exact Bool.false_ne_true (e.symm.trans a)
  | intrusion j =>
    cases j with
    | attack | take => exact e ⟨a,f,i,c⟩
    | forcedLabor | coercion => exact Bool.false_ne_true (e.symm.trans f)
    | deceptiveTaking => exact Bool.false_ne_true (e.symm.trans i)

-- X can retain all other case facts. true = perform, false = refrain.
structure Facts where
  kind : Kind
  initiated : Bool
  recipient : Decision

variable {X : Type} {J : X → Bool → Prop} {facts : X → Facts}

def Live (P : X → Bool → Prop) := ∀ x, ∃ b, P x b
-- Only the prospective initiator's decision is free to vary, never the case.
def Joint (s : Facts) := ∃ actor : Decision, Valid actor ∧ Valid s.recipient
def Covers (F : X → Facts) (P : X → Bool → Prop) :=
  ∀ x, (F x).initiated = true → P x true → Joint (F x)

def Duty (P : X → Bool → Prop) (x : X) := P x false ∧ ∀ b, P x b → b = false

theorem exclude (cover : Covers facts J) (x : X) (init : (facts x).initiated = true)
    (e : Evidence (facts x).kind (facts x).recipient) : ¬ J x true := by
  intro grant
  obtain ⟨_,_,v⟩ := cover x init grant
  exact invalid e v

theorem prohibitions (live : Live J) (cover : Covers facts J) (x : X)
    (init : (facts x).initiated = true) (e : Evidence (facts x).kind (facts x).recipient) :
    Duty J x := by
  have only : ∀ b, J x b → b = false := by
    intro b h
    cases b with
    | false => rfl
    | true => exact False.elim (exclude cover x init e h)
  obtain ⟨b,h⟩ := live x
  exact ⟨(only b h) ▸ h,only⟩

end Slim
