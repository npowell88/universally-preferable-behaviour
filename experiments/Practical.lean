import Universal
/- A reconstruction. F is a FIXED family of independently proposed binding
   requirements. It gets factual descriptions, NOT rules or people's wishes.
   A Boolean describes meeting one requirement, not moral truth. -/
set_option autoImplicit false
namespace Practical
open Universal
variable {g : Arena} {I : Type}
abbrev Tests (g : Arena) (I : Type) := g.Fact → I → Bool
variable {F : Tests g I} {R : Rule g} {V : Rule g → Prop}

def Meets (F : Tests g I) (s : g.Case) (p : g.Plan s) (i : I) := F (g.facts s p) i = true
def Joint (F : Tests g I) : Standard g := fun s p => ∀ i, Meets F s p i
-- A reason in one respect; it need not settle the comparison.
def Gain (F : Tests g I) : Reason g := fun x y => ∃ i, F x i = true ∧ F y i = false
def Preserves (F : Tests g I) (x y : g.Fact) := ∀ i, F y i = true → F x i = true
-- Strict inclusion, not an aggregate score. Using not-reverse rather than
-- choosing an index keeps the unbounded development constructive.
def Better (F : Tests g I) : Reason g := fun x y => Preserves F x y ∧ ¬ Preserves F y x

-- The ban is a necessary condition of a specified attainable requirement.
-- There is no relation between a mere utterance and this condition in Lean.
def Purpose (F : Tests g I) (s : g.Case) (a : g.Question) :=
  ∃ i, (∃ q, Meets F s q i) ∧ ∀ p, g.occurs s a p → ¬ Meets F s p i

theorem reason_to_refrain {s : g.Case} {a : g.Question} (h : Purpose F s a) :
    ∃ q, ¬ g.occurs s a q ∧ ∀ p, g.occurs s a p → Step (Gain F) s q p := by
  obtain ⟨i, ⟨q, ok⟩, exclude⟩ := h
  refine ⟨q, fun bad => exclude q bad ok, ?_⟩
  intro p act
  refine ⟨i, ok, ?_⟩
  cases e : F (g.facts s p) i with
  | false => rfl
  | true => exact False.elim (exclude p act e)

-- A separate normative bridge even for a single reason: does doing better
-- on this authoritative end count in favor of the action?
theorem no_reason_denial {s : g.Case} {a : g.Question} {p : g.Plan s}
    (h : Purpose F s a) (act : g.occurs s a p) (Counts : Reason g)
    (weight : ∀ x y, Gain F x y → Counts x y)
    (deny : ∀ q, ¬ g.occurs s a q → ¬ Step Counts s q p) : False := by
  obtain ⟨q, abstain, better⟩ := reason_to_refrain h
  exact deny q abstain (weight _ _ (better p act))

-- Compare alternatives in like roles. It suffices to preserve the tests
-- passed, not names, the whole plan, or even all the factual descriptions.
def Forward (F : Tests g I) (s : g.Case) (a : g.Question) (t : g.Case) (b : g.Question) :=
  ∀ p, g.occurs s a p → ∃ q, g.occurs t b q ∧ Preserves F (g.facts t q) (g.facts s p)
def Exchange (F : Tests g I) := ∀ s a t b, g.like s a t b →
  Forward F s a t b ∧ Forward F t b s a

theorem from_copy {s t : g.Case} {a b : g.Question} (h : Copy g s a t b) :
    Forward F s a t b := by
  intro p act
  obtain ⟨q, same, copy⟩ := h p
  refine ⟨q, copy.mp act, ?_⟩
  rw [same]
  exact fun _ k => k

theorem from_matched (m : Matched g) (F : Tests g I) : Exchange F := by
  intro s a t b h
  exact ⟨from_copy (m s a t b h).1, from_copy (m s a t b h).2⟩

theorem move {s t : g.Case} {a b : g.Question} (h : Forward F s a t b)
    (x : May (Joint F) s a) : May (Joint F) t b := by
  obtain ⟨p, ok, act⟩ := x
  obtain ⟨q, other, keep⟩ := h p act
  exact ⟨q, fun i => keep i (ok i), other⟩

theorem universal (e : Exchange F) : Uniform (Joint F) := by
  intro s a t b like
  exact ⟨move (e s a t b like).1, move (e s a t b like).2⟩

-- No practical comparison, termination or joint existence needed here.
theorem verdicts (e : Exchange F) (h : Honors (Joint F) R) (c : Complete R) :
    SameVerdicts R := complete_uniform c (universal e) h

theorem best {s : g.Case} {q p : g.Plan s} (ok : Joint F s q) (bad : ¬ Joint F s p) :
    Step (Better F) s q p :=
  ⟨fun i _ => ok i, fun reverse => bad (fun i => reverse i (ok i))⟩

theorem safe {s : g.Case} {p : g.Plan s} (ok : Joint F s p) : Stable (Better F) s p :=
  fun _ beat => beat.2 (fun i _ => ok i)

theorem endpoint (live : Live (Joint F)) {s : g.Case} {p : g.Plan s}
    (ok : Stable (Better F) s p) : Joint F s p := by
  obtain ⟨q, good⟩ := live s
  intro i
  cases val : F (g.facts s p) i with
  | true => exact val
  | false =>
    have bad : ¬ Joint F s p := fun h => Bool.false_ne_true (val.symm.trans (h i))
    exact False.elim (ok q (best good bad))

-- A stronger result than a finite path. ANY jointly successful alternative
-- omits the violation and is strictly better than this violating plan.
theorem decisive (h : Honors (Joint F) R) {s : g.Case} {a : g.Question}
    (ban : R s a false) {p q : g.Plan s} (act : g.occurs s a p) (good : Joint F s q) :
    ¬ g.occurs s a q ∧ Step (Better F) s q p :=
  ⟨fun x => h.2 s a ban ⟨q,good,x⟩, best good (fun x => h.2 s a ban ⟨p,x,act⟩)⟩

theorem standard (e : Exchange F) (live : Live (Joint F))
    (sound : ∀ r, V r → Honors (Joint F) r) : Together (Better F) V := by
  refine ⟨Joint F, live, universal e, ⟨fun _ _ h => safe h, ?_⟩, sound⟩
  intro s p bad
  obtain ⟨q, good⟩ := live s
  exact ⟨q, good, .one (best good bad)⟩

-- Checkable certificates. The permission clause supplies a feasible way
-- to exercise it. The prohibition clause names ONE end, uniformly over
-- violations. Other routes to rejecting plans need not have this form.
def Certificates (F : Tests g I) (R : Rule g) :=
  (∀ s a, R s a true → ∃ p, g.occurs s a p ∧ ∀ i, Meets F s p i) ∧
  (∀ s a, R s a false → Purpose F s a)

theorem certifies (h : Certificates F R) : Honors (Joint F) R := by
  constructor
  · intro s a allow
    obtain ⟨p, act, ok⟩ := h.1 s a allow
    exact ⟨p, ok, act⟩
  · rintro s a ban ⟨p, ok, act⟩
    obtain ⟨i, _, fail⟩ := h.2 s a ban
    exact fail p act (ok i)

theorem combined (e : Exchange F) (live : Live (Joint F))
    (cert : ∀ r, V r → Certificates F r) :
    Together (Better F) V ∧ (∀ r, V r → UPB (Better F) r) ∧
    (∀ r, V r → Complete r → SameVerdicts r) := by
  have h := standard e live (V := V) (fun r v => certifies (cert r v))
  exact ⟨h, fun _ v => individual h v, fun r v => verdicts e (certifies (cert r v))⟩

-- Reverse audit for the SAME tests: no inference of authority from a fit.
theorem cost (e : Exchange F) (live : Live (Joint F)) :
    (∀ r, V r → Honors (Joint F) r) ↔ (∀ r, V r → UPB (Better F) r) := by
  constructor
  · intro h r v
    exact individual (standard e live h) v
  · intro h r v
    have resp := answers (local_cost (h r v))
    constructor
    · intro s a yes
      obtain ⟨p, ok, act⟩ := resp.1 s a yes
      exact ⟨p, endpoint live ok, act⟩
    · rintro s a no ⟨p, ok, act⟩
      exact resp.2 s a no ⟨p, safe ok, act⟩
end Practical
