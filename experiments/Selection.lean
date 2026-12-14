import Means
set_option autoImplicit false
namespace Selection
open Necessity
variable {A W R : Type} {f : Frame A W R} {P : A → Prop}

-- The same feasible scenes and the same role tests across every restriction.
-- No implication that a smaller menu is itself a morally valid restriction.
def Robust (f : Frame A W R) (P : A → Prop) :=
  ∀ S : A → Prop, (∀ a, S a → P a) → (∃ a, S a) → Fits f S

theorem exact_cost : Robust f P ↔ Covers f P := by
  constructor
  · intro all a yes
    obtain ⟨b,eq,h⟩ := all (fun b => b = a) (by rintro _ rfl; exact yes) ⟨a,rfl⟩
    exact eq ▸ h
  · rintro cover s sub ⟨a,x⟩
    exact ⟨a,x,cover a (sub a x)⟩

-- It suffices that each option can be singled out in SOME accepted code
-- with a jointly willable option. This assumption is deliberately exposed.
theorem selectable (admitted : (A → Prop) → Prop)
    (someJoint : ∀ S, admitted S → Fits f S)
    (single : ∀ a, P a → ∃ S, admitted S ∧ Required S a) : Covers f P := by
  intro a yes
  obtain ⟨s,h,_,only⟩ := single a yes
  obtain ⟨b,chosen,agree⟩ := someJoint s h
  exact only b chosen ▸ agree

-- The old fixed-comparison interpretation does not let us do this freely.
-- If a code singles out a by banning every b ≠ a, no other passing code
-- can grant one of those b's under this very same comparison.
open Universal
variable {g : Arena} {B : Reason g} {C : Rule g} {s : g.Case}

def Select (B : Reason g) (s : g.Case) (a : g.Question) :=
  ∃ D, UPB B D ∧ D s a true ∧ ∀ b, b ≠ a → D s b false

theorem blocks {a b : g.Question} (ok : UPB B C) (yes : C s b true)
    (diff : b ≠ a) : ¬ Select B s a := by
  rintro ⟨d,h,_,ban⟩
  exact RuleTest.clash h (ban b diff) (RuleTest.can_grant ok yes)

theorem preserves_choice : Trial.Passes true ∧ Necessity.Covers Trial.frame (Trial.valid true) ∧
    (∀ s, Trial.rule true s .gift true ∧ Trial.rule true s .refrain true ∧
      ¬ Select (Practical.Better (Trial.checks true)) s .gift) := by
  refine ⟨Trial.passes true,(Trial.coverage_cost _).mpr ⟨fun x => Bool.false_ne_true x,
    fun x => Bool.false_ne_true x⟩,fun s => ⟨rfl,rfl,?_⟩⟩
  exact blocks (Trial.valid_rule true) (s := s) (b := Trial.Act.refrain) rfl
    (fun eq => Trial.Act.noConfusion eq)

-- Any truly optional act is permitted, but the converse needs an
-- alternative. Neither having a joint witness nor a rival desire supplies it.
theorem no_middle {a : A} (forbid : ¬ P a) :
    ¬ Required P a ∧ ¬ Criteria.Optional P a :=
  ⟨fun h => forbid h.1,fun h => forbid h.1⟩

-- A nontrivial route for a restricted domain. Every failure of same-act
-- willing must be accounted for by a loss in the protected task. We use
-- the constructive disjunction, not a contrapositive in disguise.
theorem in_scope {K : Type} {loss : A → K → Prop} {scope : A → Prop}
    (finite : Means.FiniteMenu K) (floor : Means.Floor P loss)
    (peer : Means.Peer P loss) (merge : Means.Merge P loss)
    (casesInScope : ∀ p, scope p → Joint f p ∨ ∃ k, loss p k) :
    Covers f (fun p => P p ∧ scope p) := by
  rintro p ⟨yes,dom⟩
  apply (casesInScope p dom).resolve_right
  rintro ⟨i,hit⟩
  exact Means.protect finite floor peer merge p yes i hit
end Selection
