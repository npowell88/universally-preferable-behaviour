import Direct
/-! Two readings of a public justification. A passing permission is not
itself a passing prohibition of the other person's contrary choice. -/
set_option autoImplicit false
namespace Enforcement
open Direct Direct.Universal

-- The same comparison must be used throughout. A fresh ranking per answer
-- would not test consistency. A partial rule must actually say yes or no.
variable {g : Arena} {B : Reason g} {R : Rule g}

def Supported (b : Reason g) (s : g.Case) (a : g.Question) (v : Bool) :=
  ∃ r : Rule g, UPB b r ∧ r s a v

-- Every explicit permission (and every explicit ban) already has a
-- justification in this rule-level sense, even for an incomplete code.
theorem public_answer (u : UPB B R) {s : g.Case} {a : g.Question} {v : Bool}
    (h : R s a v) : Supported B s a v := ⟨R,u,h⟩

-- If one standard can exercise the option, a second grounded standard
-- cannot reject every such plan under the very same comparison.
theorem consistent {s : g.Case} {a : g.Question}
    (y : Supported B s a true) (n : Supported B s a false) : False := by
  obtain ⟨_,⟨_,_,_,g₁,h₁⟩,yes⟩ := y
  obtain ⟨_,⟨_,_,_,g₂,h₂⟩,no⟩ := n
  obtain ⟨p,ok,act⟩ := h₁.1 s a yes
  obtain ⟨_,_,path⟩ := g₂.2 s p (fun ok' => h₂.2 s a no ⟨p,ok',act⟩)
  cases path with
  | one h => exact g₁.1 s p ok _ h
  | more h _ => exact g₁.1 s p ok _ h

theorem exact_answer (u : UPB B R) (total : Complete R)
    (s : g.Case) (a : g.Question) (v : Bool) : Supported B s a v ↔ R s a v := by
  refine ⟨?_,public_answer u⟩
  intro h
  cases v with
  | true => exact (total s a).resolve_right (fun n => consistent h (public_answer u n))
  | false => exact (total s a).resolve_left (fun y => consistent (public_answer u y) h)

-- A link designates the particular contrary conduct supposedly subject
-- to enforcement. No linkage is inferred just from conflicting wishes.
structure Link (g : Arena) where
  intervention : g.Case
  action : g.Question
  other : g.Case
  contrary : g.Question

def Warrant (b : Reason g) (r : Rule g) (l : Link g) :=
  r l.intervention l.action true → Supported b l.other l.contrary false

theorem exclude_grant {l : Link g} (u : UPB B R) (w : Warrant B R l)
    (free : R l.other l.contrary true) : ¬ R l.intervention l.action true :=
  fun yes => consistent (public_answer u free) (w yes)

-- The price of this reading: under the other person's liberty, it is
-- exactly exclusion of that grant, not a weaker local condition.
theorem local_cost {l : Link g} (u : UPB B R) (free : R l.other l.contrary true) :
    Warrant B R l ↔ ¬ R l.intervention l.action true :=
  ⟨fun w => exclude_grant u w free,fun no yes => False.elim (no yes)⟩

theorem explicit_ban {l : Link g} (u : UPB B R) (total : Complete R)
    (w : Warrant B R l) (free : R l.other l.contrary true) :
    R l.intervention l.action false :=
  (total _ _).resolve_left (exclude_grant u w free)

-- Back on the original domain: testing the act behind each publicly
-- supportable permission. Joint here is valid authorization, not desire.
def ExerciseTest (b : Reason arena) := ∀ s : Scene,
  s.f.act.context = .initiated → Supported b s true true → Joint s.f

theorem exercise_cost {b : Reason arena} {J : Standard arena}
    (u : UPB b (report J)) (total : Complete (report J)) : ExerciseTest b ↔ Covers J := by
  constructor
  · exact fun t s i y => t s i (public_answer u (s := s) (a := true) (v := true) y)
  · exact fun c s i y => c s i ((exact_answer u total s true true).mp y)

theorem five_from_exercise {b : Reason arena} {J : Standard arena}
    (u : UPB b (report J)) (live : Live J) (t : ExerciseTest b) :
    AllFive (fun a => ∀ s : Scene, s.f.act = a → Duty J s) :=
  five live (fun s i y => t s i (public_answer u (s := s) (a := true) (v := true) y))

end Enforcement
