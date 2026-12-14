import Claims
set_option autoImplicit false
namespace Criteria
open Necessity
variable {A W R : Type} {f : Frame A W R} {P : A → Prop}

-- A group's common choice, the will of individual members, and the
-- answers they give about a permission are different predicates.
def Duty (P D : A → Prop) := (∃ a, P a) ∧ ∀ a, P a → D a

-- A necessary test for a *mandatory* action does not, without more,
-- test optional actions. The exact missing case is stated separately.
def MustPass (f : Frame A W R) (P : A → Prop) := ∀ a, Required P a → Joint f a
def Optional (P : A → Prop) (a : A) := P a ∧ ∃ b, P b ∧ b ≠ a

theorem optional_gap {a : A} (must : MustPass f P) (fails : ¬ Joint f a)
    (split : (∀ b, P b → b = a) ∨ ∃ b, P b ∧ b ≠ a) :
    P a ↔ Optional P a := by
  refine ⟨fun yes => ⟨yes,?_⟩,fun h => h.1⟩
  exact split.resolve_left (fun only => fails (must a ⟨yes,only⟩))

-- For every plan in any population, not just the two-person examples.
-- M and T can overlap. A common successful plan must really exist.
theorem both_duties {M T : A → Prop} (live : ∃ p, P p) (test : Covers f P)
    (noM : ∀ a, M a → ¬ Joint f a) (noT : ∀ a, T a → ¬ Joint f a) :
    Duty P (fun a => ¬ M a ∧ ¬ T a) ∧
    ∃ a, P a ∧ Joint f a ∧ ¬ M a ∧ ¬ T a := by
  have avoid : ∀ a, P a → ¬ M a ∧ ¬ T a := fun a good =>
    ⟨fun m => noM a m (test a good),fun t => noT a t (test a good)⟩
  obtain ⟨a,good⟩ := live
  exact ⟨⟨⟨a,good⟩,avoid⟩,a,good,test a good,avoid a good⟩

-- Individual willingness of each role somewhere is not enough. The
-- witness of opposition may vary across realizations of the act.
theorem opposed {a : A} (h : ∀ w, f.realizes a w → ∃ r, ¬ f.wills a w r) :
    ¬ Joint f a := by
  rintro ⟨w,occ,all⟩
  obtain ⟨r,no⟩ := h w occ
  exact no (all r)

-- A rule permitting an opposed option can inherit the willing witness
-- for abstention from a more restrictive rule.
theorem inherits {Q : A → Prop} (more : ∀ a, P a → Q a) (ok : Fits f P) : Fits f Q := by
  obtain ⟨a,h,w⟩ := ok
  exact ⟨a,more a h,w⟩
end Criteria

namespace RuleTest
open Universal
variable {g : Arena} {B : Reason g} {R : Rule g}

-- Here UPB is the exact OLD predicate on RULES. The probe makes only
-- one assertion: this act is allowed in this case, not commanded.
def grant (g : Arena) (s : g.Case) (a : g.Question) : Rule g :=
  fun t b v => t = s ∧ b = a ∧ v = true

-- A partial code of two negative duties, not an exhaustive positive code.
def abstain (g : Arena) (m t : g.Question) : Rule g :=
  fun _ b v => (b = m ∨ b = t) ∧ v = false

theorem weaker {S : Rule g} (ok : UPB B R) (sub : ∀ s a v, S s a v → R s a v) :
    UPB B S := by
  obtain ⟨j,l,u,obj,h⟩ := ok
  exact ⟨j,l,u,obj,fun s a yes => h.1 s a (sub _ _ _ yes),
    fun s a no => h.2 s a (sub _ _ _ no)⟩

theorem can_grant {s : g.Case} {a : g.Question} (ok : UPB B R) (yes : R s a true) :
    UPB B (grant g s a) := by
  apply weaker ok
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  exact yes

-- A ban under one accepted standard excludes the bare permission under
-- ANY passing standard for the SAME comparison B, not just the same J.
theorem clash {s : g.Case} {a : g.Question} (ok : UPB B R) (ban : R s a false) :
    ¬ UPB B (grant g s a) := by
  intro h
  exact (answers (local_cost ok)).2 s a ban
    ((answers (local_cost h)).1 s a ⟨rfl,rfl,rfl⟩)

-- No circular invocation of a possibly nonexistent code: some rule must
-- pass for B. Otherwise EVERY grant fails vacuously, as does every ban.
theorem negative_iff (one : UPB B R) (m t : g.Question) :
    UPB B (abstain g m t) ↔
      ∀ s, ¬ UPB B (grant g s m) ∧ ¬ UPB B (grant g s t) := by
  constructor
  · intro h s
    exact ⟨clash h ⟨.inl rfl,rfl⟩,clash h ⟨.inr rfl,rfl⟩⟩
  · intro fail
    obtain ⟨j,l,u,obj,_⟩ := one
    have build : ∀ s a, May j s a → UPB B (grant g s a) := by
      intro s a may
      refine ⟨j,l,u,obj,?_,?_⟩
      · rintro _ _ ⟨rfl,rfl,_⟩
        exact may
      · rintro _ _ ⟨_,_,bad⟩
        cases bad
    refine ⟨j,l,u,obj,?_,?_⟩
    · rintro _ _ ⟨_,bad⟩
      cases bad
    · rintro s a ⟨eq,_⟩ may
      rcases eq with rfl | rfl
      · exact (fail s).1 (build s a may)
      · exact (fail s).2 (build s a may)

theorem consequence (m t : g.Question) (ok : UPB B (abstain g m t)) (s : g.Case) :
    (∃ p, Stable B s p) ∧ ∀ p, Stable B s p → ¬ g.occurs s m p ∧ ¬ g.occurs s t p := by
  have bans := (answers (local_cost ok)).2
  obtain ⟨j,l,_,obj,_⟩ := ok
  obtain ⟨p,h⟩ := l s
  exact ⟨⟨p,obj.1 s p h⟩,fun q good =>
    ⟨fun a => bans s m ⟨.inl rfl,rfl⟩ ⟨q,good,a⟩,
     fun a => bans s t ⟨.inr rfl,rfl⟩ ⟨q,good,a⟩⟩⟩

-- If a valid code actually answers the question, failure of the grant
-- forces an express ban. Mere silence is not an express ban.
theorem complete_ban {s : g.Case} {a : g.Question} (ok : UPB B R) (full : Complete R)
    (fail : ¬ UPB B (grant g s a)) : R s a false :=
  (full s a).resolve_left (fun yes => fail (can_grant ok yes))

-- What would be required of the original fixed practical tests? No
-- uniform single ground (P4) is required for this equivalence.
theorem practical_cost {I : Type} {F : Practical.Tests g I} (e : Practical.Exchange F)
    (l : Live (Practical.Joint F)) (s : g.Case) (a : g.Question) :
    UPB (Practical.Better F) (grant g s a) ↔ May (Practical.Joint F) s a := by
  have iff := Practical.cost (V := fun r => r = grant g s a) e l
  constructor
  · intro valid
    exact (iff.mpr (by rintro _ rfl; exact valid) _ rfl).1 s a ⟨rfl,rfl,rfl⟩
  · intro h
    have honors : Honors (Practical.Joint F) (grant g s a) := by
      constructor
      · rintro _ _ ⟨rfl,rfl,_⟩
        exact h
      · rintro _ _ ⟨_,_,bad⟩
        cases bad
    exact iff.mp (by rintro _ rfl; exact honors) _ rfl
end RuleTest
