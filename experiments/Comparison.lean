import PersonalTest
set_option autoImplicit false
namespace Wish
open Direct Direct.Universal
/-! Two-role ordinal scores: compare each person only to themselves, never
sum scores across people. A method is evaluated after the answer. -/
abbrev Score := Role → Bool → Nat
def Dominates (v : Score) (a b : Bool) :=
  (∀ r, v r b ≤ v r a) ∧ ∃ r, v r b < v r a

def Respects (P : Bool → Prop) (v : Score) :=
  ∀ a b, Dominates v a b → ¬ P b

-- An explicit new moral premise: a strictly dominated option is inadmissible.
-- Only the no-desire comparison is required. Transfer of the exclusion is
-- one-directional; mutual invariance and a full ranking are not necessary.
abbrev Policy := Nat → Bool → Prop
def NoCreation (P : Policy) := ∀ n, P n true → P 0 true

theorem removeWish {P : Policy} {v : Score} (transport : NoCreation P)
    (norm : Respects (P 0) v) (loss : Dominates v false true) :
    ∀ n, ¬ P n true := fun n ok => norm false true loss (transport n ok)

def readPolicy (J : Standard arena) (s : Scene) : Policy :=
  fun n b => J (atStrength s n) b

theorem transportOfUniform {J : Standard arena} (u : Uniform J) (s : Scene) :
    NoCreation (readPolicy J s) := fun n ok => (unchanged u s 0 true).mpr ((unchanged u s n true).mp ok)

theorem localDuty {J : Standard arena} {s : Scene} {v : Score}
    (l : Live J) (u : Uniform J) (norm : Respects (readPolicy J s 0) v)
    (loss : Dominates v false true) : Duty J s := by
  apply only_refrain l s
  exact fun ok => removeWish (transportOfUniform u s) norm loss 0 ((unchanged u s 0 true).mpr ok)

-- A genuine limitation: if the score already singles out stopping and we
-- fix the same uniform live two-plan setting, the norm costs exactly the ban.
theorem localPrice {J : Standard arena} {s : Scene} {v : Score}
    (l : Live J) (u : Uniform J) (loss : Dominates v false true) :
    Respects (readPolicy J s 0) v ↔ Duty J s := by
  refine ⟨fun norm => localDuty l u norm loss,?_⟩
  intro duty a b dom ok
  have hb := duty.2 b ((unchanged u s 0 b).mp ok)
  change b = false at hb
  subst b
  obtain ⟨r,h⟩ := dom.2
  cases a
  · exact Nat.lt_irrefl _ h
  · exact Nat.not_lt_of_ge (loss.1 r) h

-- If the only two stakes are private tastes, consider BOTH neutralizations.
-- n: actor's wish for performance. m: recipient's wish for abstention.
-- A decision is not a taste: these numbers say nothing about authorization.
def tastes (n m : Nat) : Score
  | .initiator, true => n
  | .recipient, false => m
  | _, _ => 0

theorem abstainWins {m : Nat} (h : 0 < m) : Dominates (tastes 0 m) false true := by
  refine ⟨?_,.recipient,h⟩
  intro r; cases r
  · exact Nat.le_refl 0
  · exact Nat.zero_le m

theorem takeWins {n : Nat} (h : 0 < n) : Dominates (tastes n 0) true false := by
  refine ⟨?_,.initiator,h⟩
  intro r; cases r
  · exact Nat.zero_le n
  · exact Nat.le_refl 0

theorem actualConflict {n m : Nat} (a : 0 < n) (b : 0 < m) :
    ¬ Dominates (tastes n m) false true ∧ ¬ Dominates (tastes n m) true false :=
  ⟨fun d => Nat.not_le_of_lt a (d.1 .initiator),fun d => Nat.not_le_of_lt b (d.1 .recipient)⟩

-- If every positive private wish can be removed without losing permission
-- to satisfy it, the same reasoning in reverse removes BOTH live options.
theorem mirror {P : Nat → Nat → Bool → Prop} {n m : Nat} (a : 0 < n) (b : 0 < m)
    (one : ∃ x, P n m x)
    (dropA : P n m true → P 0 m true) (dropB : P n m false → P n 0 false)
    (first : Respects (P 0 m) (tastes 0 m)) (second : Respects (P n 0) (tastes n 0)) : False := by
  obtain ⟨x,ok⟩ := one
  cases x
  · exact second true false (takeWins a) (dropB ok)
  · exact first false true (abstainWins b) (dropA ok)

-- Name independence is weaker than NoCreation; even strict dominance
-- everywhere need not ban either option in an actual clash of interests.
def undominated (n m : Nat) (b : Bool) := ∀ x, ¬ Dominates (tastes n m) x b

theorem independent : (∀ n m, Respects (undominated n m) (tastes n m)) ∧
    (∀ n m, ∃ x, undominated n m x) ∧ (∀ x, undominated 1 1 x) ∧
    ¬ NoCreation (fun n => undominated n 1) := by
  have self (n m : Nat) (x : Bool) : ¬ Dominates (tastes n m) x x := by
    rintro ⟨_,r,h⟩; exact Nat.lt_irrefl _ h
  have both (x : Bool) : undominated 1 1 x := by
    intro y
    have conflicts := actualConflict (n := 1) (m := 1) (by decide) (by decide)
    cases x <;> cases y
    · exact self _ _ _
    · exact conflicts.2
    · exact conflicts.1
    · exact self _ _ _
  refine ⟨fun _ _ x _ d ok => ok x d,?_,both,fun h => h 1 (both true) false (abstainWins (by decide))⟩
  intro n m
  cases n with
  | zero =>
    refine ⟨false,?_⟩
    intro x
    cases x
    · exact self _ _ _
    · rintro ⟨_,r,h⟩
      cases r
      · exact Nat.lt_irrefl 0 h
      · exact Nat.not_lt_zero m h
  | succ k =>
    refine ⟨true,?_⟩
    intro x
    cases x
    · exact fun d => Nat.not_le_of_lt (Nat.succ_pos k) (d.1 .initiator)
    · exact self _ _ _

-- Alternative reading: resources or opportunities, not intensity of taste.
-- A loss of use can persist even if Bob feels indifferent. Whether it is
-- decisive is a moral question; the loss is not deduced from the word 'no'.
def lostUse : Score := tastes 0 1

theorem restricted : Live Audit.loose ∧ Uniform Audit.loose ∧
    Grounded Audit.loosePrefer Audit.loose ∧ ¬ Covers Audit.loose ∧
    Respects (readPolicy Audit.loose bike 0) lostUse ∧ Duty Audit.loose bike ∧
    Audit.loose (Audit.scene Audit.bike) true := by
  have l := Audit.rival.1
  have u := Audit.rival.2.1
  have d := only_refrain l bike Ideas.savings_matter.1
  refine ⟨l,u,?_,Audit.rival.2.2.2.2.2.2.1,?_,d,Ideas.savings_matter.2.2⟩
  · exact ⟨fun _ _ ok _ step => step.2 ok,
      fun s _ bad => ⟨false,Or.inl (refrain s.f),.one ⟨Or.inl (refrain s.f),bad⟩⟩⟩
  · exact (localPrice l u (abstainWins (m := 1) (by decide))).mpr d

-- Granting a comparison of material interests in one case is NOT granting
-- it in every case. Covers is sufficient for the local exclusion in this case.
theorem oneWay {J : Standard arena} (l : Live J) (u : Uniform J) (a5 : Covers J) :
    Respects (readPolicy J bike 0) lostUse := by
  apply (localPrice l u (abstainWins (m := 1) (by decide))).mpr
  exact only_refrain l bike (fun h => Bool.false_ne_true (((Audit.cost J).mp a5 bike rfl h).1))

-- Adding the *universal* zero-wish comparison for every failed initiation
-- would just recreate Covers. A family of scores must be fixed, not fitted.
theorem globalPrice {J : Standard arena} (l : Live J) (u : Uniform J) (v : Scene → Score)
    (costly : ∀ s : Scene, s.f.act.context = .initiated → ¬ Joint s.f → Dominates (v s) false true) :
    (∀ s : Scene, s.f.act.context = .initiated → ¬ Joint s.f → Respects (readPolicy J s 0) (v s))
      ↔ Covers J := by
  constructor
  · intro norm s i ok
    apply (joint_iff s.f).mpr
    have d : Valid (s.f.w .recipient) ∨ ¬ Valid (s.f.w .recipient) := by
      unfold Valid; exact Decidable.em _
    rcases d with yes|no
    · exact yes
    · have fail : ¬ Joint s.f := fun h => no ((joint_iff s.f).mp h)
      exact (norm s i fail false true (costly s i fail) ((unchanged u s 0 true).mpr ok)).elim
  · intro c s i fail
    exact (localPrice l u (costly s i fail)).mpr (only_refrain l s (fun h => fail (c s i h)))
end Wish
