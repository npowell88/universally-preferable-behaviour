/-
  A rule-first reconstruction. Lean 4.12.0, no imports.
  Work at one fixed set of relevant facts. A is a set of mutually exclusive
  alternatives, R the roles in this case, W possible realizations. The code p
  says which alternatives comply. Conclusions apply at each such case.
-/
set_option autoImplicit false
namespace Necessity

section Correction
variable {A R : Type} {p : A → Prop} {v : R → A → Bool}

-- v r a is the answer given from role r to "Does the standard permit a?"
-- This is a correctness test relative to p, not an assertion that p is true.
def Accurate (p : A → Prop) (v : R → A → Bool) :=
  ∀ r a, v r a = true ↔ p a

def SameVerdict (v : R → A → Bool) := ∀ r s a, v r a = v s a

-- If the answers agree in like cases, checking one suffices, and conversely.
theorem public_standard (r : R) : Accurate p v ↔
    SameVerdict v ∧ (∀ a, v r a = true ↔ p a) := by
  constructor
  · intro ok
    refine ⟨?_, ok r⟩
    intro i j a
    have h := (ok i a).trans (ok j a).symm
    cases hi : v i a <;> cases hj : v j a
    · rfl
    · exact hi.symm.trans (h.mpr hj)
    · exact (h.mp hi).symm.trans hj
    · rfl
  · rintro ⟨same, localTest⟩ i a
    rw [same i r a]
    exact localTest a

-- The additional accuracy norm is about acts of ANSWERING. It ranks a
-- correct answer over its opposite, not all permitted acts over each other.
def FavorsTruth (v : R → A → Bool) (better : R → A → Bool → Bool → Prop) :=
  ∀ r a, better r a (v r a) (!(v r a)) ∧ ¬ better r a (!(v r a)) (v r a)

def SharedReason (better : R → A → Bool → Bool → Prop) :=
  ∃ a x y, x ≠ y ∧ ∀ r, better r a x y ∧ ¬ better r a y x

theorem shared_reason {better : R → A → Bool → Bool → Prop}
    (ok : Accurate p v) (truth : FavorsTruth v better) (r : R) (a : A) :
    SharedReason better := by
  refine ⟨a, v r a, !(v r a), ?_, ?_⟩
  · cases v r a <;> decide
  · intro s
    rw [((public_standard r).mp ok).1 r s a]
    exact truth s a
end Correction

structure Frame (A W R : Type) where
  realizes : A → W → Prop
  wills : A → W → R → Prop

section Conduct
variable {A W R : Type} {f : Frame A W R} {p : A → Prop} {v : R → A → Bool}

-- One and the same occurrence across the roles; not actual unanimity.
def Joint (f : Frame A W R) (a : A) :=
  ∃ w, f.realizes a w ∧ ∀ r, f.wills a w r

def Fits (f : Frame A W R) (p : A → Prop) := ∃ a, p a ∧ Joint f a
def Covers (f : Frame A W R) (p : A → Prop) := ∀ a, p a → Joint f a

def Required (p : A → Prop) (a : A) := p a ∧ ∀ b, p b → b = a

-- In an ideal scene, each role wills some choice it considers permissible.
-- They need not will the same choice. Neither sentence is about mere conduct.
def Motivated (f : Frame A W R) (v : R → A → Bool) (w : W) :=
  ∀ r, ∃ b, v r b = true ∧ f.wills b w r

def Ideal (f : Frame A W R) (p : A → Prop) (v : R → A → Bool) :=
  ∃ a w, p a ∧ f.realizes a w ∧ Motivated f v w

-- Even the rival below grants a motivated realization for EACH permission.
def Exercisable (f : Frame A W R) (p : A → Prop) (v : R → A → Bool) :=
  ∀ a, p a → ∃ w, f.realizes a w ∧ Motivated f v w

-- More general than a single required act: for any requirement D shared by
-- all compliant choices, each role can simultaneously will a way to meet D.
theorem necessary_content (ok : Accurate p v) (ideal : Ideal f p v)
    {D : A → Prop} (duty : ∀ a, p a → D a) :
    ∃ a w, p a ∧ f.realizes a w ∧ D a ∧ ∀ r, ∃ b, D b ∧ f.wills b w r := by
  obtain ⟨a, w, pa, real, mot⟩ := ideal
  refine ⟨a, w, pa, real, duty a pa, ?_⟩
  intro r
  obtain ⟨b, yes, will⟩ := mot r
  exact ⟨b, duty b ((ok r b).mp yes), will⟩

theorem required_joint (ok : Accurate p v) (ideal : Ideal f p v)
    {a : A} (must : Required p a) : Joint f a := by
  obtain ⟨b, w, _, real, eq, all⟩ :=
    necessary_content ok ideal (D := fun b => b = a) must.2
  refine ⟨w, eq ▸ real, ?_⟩
  intro r
  obtain ⟨c, same, will⟩ := all r
  exact same ▸ will

-- Audit in reverse. With a sole compliant outcome and accurate answers,
-- the ideal-scene premise costs EXACTLY joint willing, not less.
theorem ideal_cost (ok : Accurate p v) {a : A} (must : Required p a) :
    Ideal f p v ↔ Joint f a := by
  constructor
  · exact fun ideal => required_joint ok ideal must
  · rintro ⟨w, real, all⟩
    exact ⟨a, w, must.1, real, fun r => ⟨a, (ok r a).mpr must.1, all r⟩⟩

-- Here 'valid' remains uninterpreted. These are the costs of this derivation.
theorem categorical_necessity (valid : (A → Prop) → Prop)
    (standard : ∀ q, valid q → ∃ u, Accurate q u ∧ Ideal f q u)
    (h : valid p) {a : A} (must : Required p a) : Joint f a := by
  obtain ⟨u, ok, ideal⟩ := standard p h
  exact required_joint ok ideal must

-- If the only binding requirement is compliance, demanding that each ideal
-- participant will ALL permissions at once would eliminate genuine choice.
theorem simultaneous_endorsement_collapse {w : W} (r : R)
    (single : ∀ a b, f.wills a w r → f.wills b w r → a = b)
    (all : ∀ a, p a → f.wills a w r) {a : A} (ha : p a) : Required p a :=
  ⟨ha, fun b hb => single b a (all b hb) (all a ha)⟩
end Conduct

/- Claims are distinct from acts. D indexes demands, G their relevant grounds.
   The grounds are supplied by a proposed argument; equal names or a pair of
   personal desires alone do not establish that ALL relevant grounds match. -/
structure Claims (A D G : Type) where
  grounds : D → G
  met : D → A → Prop
  binding : D → Prop
  imposes : A → D → Prop

section Reciprocity
variable {A D G : Type} {c : Claims A D G} {p : A → Prop}

def Impartial (c : Claims A D G) :=
  ∀ d e, c.grounds d = c.grounds e → (c.binding d ↔ c.binding e)

def Feasible (c : Claims A D G) := ∃ a, ∀ d, c.binding d → c.met d a

def Conflict (c : Claims A D G) (d e : D) := ∀ a, c.met d a → c.met e a → False

def Matched (c : Claims A D G) (d : D) :=
  ∃ e, c.grounds d = c.grounds e ∧ Conflict c d e

-- Not a moral premise about permission. No unilateral entitlement can arise
-- from reasons that are just as strong for an incompatible demand.
theorem neither_binding (same : Impartial c) (possible : Feasible c)
    {d e : D} (equal : c.grounds d = c.grounds e) (apart : Conflict c d e) :
    ¬ c.binding d ∧ ¬ c.binding e := by
  obtain ⟨a, meets⟩ := possible
  have iff := same d e equal
  exact ⟨fun h => apart a (meets d h) (meets e (iff.mp h)),
         fun h => apart a (meets d (iff.mpr h)) (meets e h)⟩

-- This is a separate proposed moral premise, NOT part of impartiality.
-- 'imposes' must be identified independently of the verdict of permission.
def Warrant (c : Claims A D G) (p : A → Prop) :=
  ∀ a d, c.imposes a d → p a → c.binding d

def Bare (c : Claims A D G) (a : A) := ∃ d, c.imposes a d ∧ Matched c d

theorem no_bare_imposition (same : Impartial c) (possible : Feasible c)
    (link : Warrant c p) {a : A} (bare : Bare c a) : ¬ p a := by
  obtain ⟨d, imp, e, eq, apart⟩ := bare
  exact fun ha => (neither_binding same possible eq apart).1 (link a d imp ha)

-- Audit: on a domain containing ONLY matched impositions, the warrant costs
-- exactly the ban. It needs an independent defense beyond this domain.
theorem warrant_cost (same : Impartial c) (possible : Feasible c)
    (domain : ∀ a d, c.imposes a d → Matched c d) :
    Warrant c p ↔ ∀ a, Bare c a → ¬ p a := by
  constructor
  · exact fun link _ => no_bare_imposition same possible link
  · intro ban a d imp ha
    exact False.elim (ban a ⟨d, imp, domain a d imp⟩ ha)

-- To handle all permissions one must also account for the range of options.
-- The scope hypothesis classifies options, and does not follow from debate.
theorem strong_in_scope {W R : Type} {f : Frame A W R} {v : R → A → Bool}
    (ok : Accurate p v) (ideal : Ideal f p v)
    (same : Impartial c) (possible : Feasible c) (link : Warrant c p)
    (scope : ∀ a, p a → Required p a ∨ Joint f a ∨ Bare c a) : Covers f p := by
  intro a ha
  rcases scope a ha with must | joint | bare
  · exact required_joint ok ideal must
  · exact joint
  · exact False.elim (no_bare_imposition same possible link bare ha)
end Reciprocity

end Necessity
