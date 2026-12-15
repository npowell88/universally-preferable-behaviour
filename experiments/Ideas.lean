import Audit
/-! Exploratory checks against Direct, Lean 4.12.0. No changes to its definitions. -/
set_option autoImplicit false
namespace Ideas
open Direct Direct.Universal

-- A correction path between distinct Boolean plans contains the direct crossing.
theorem crossing {R : Bool → Bool → Prop} {x y : Bool} (h : Improves R x y) :
    x = false → y = true → R false true := by
  induction h with
  | one e => intro e1 e2; subst_vars; exact e
  | @more y z e _ ih =>
    intro hx hz
    cases y with
    | false => subst z; exact e
    | true => exact ih hx rfl

variable {B : Reason arena} {J : Standard arena}
theorem local_test (g : Grounded B J) (s : Scene) :
    ¬ J s true ↔ B (s.f,false) (s.f,true) := by
  constructor
  · intro n
    obtain ⟨q,hq,c⟩ := g.2 s true n
    change Bool at q
    cases q with
    | false => exact crossing (R := Step B s) c rfl rfl
    | true => exact (n hq).elim
  · exact fun step yes => g.1 s true yes false step

theorem price (g : Grounded B J) : Covers J ↔ Priority B := by
  constructor
  · intro h f i fail
    exact (local_test g (Audit.scene f)).mp (fun ok => fail (h _ i ok))
  · intro h s i ok
    have em : Valid (s.f.w .recipient) ∨ ¬ Valid (s.f.w .recipient) := by
      unfold Valid; exact Decidable.em _
    rcases em with v|nv
    · exact (joint_iff _).mpr v
    · exact ((local_test g s).mpr (h s.f i (fun j => nv ((joint_iff _).mp j))) ok).elim

-- A narrower test: count only descriptions admitting no joint realization.
def structural (J : Standard arena) := ∀ s : Scene,
  s.f.act.context = .initiated → J s true → Share s.f.act

theorem weaken (h : Covers J) : structural J := by
  intro s i ok
  obtain ⟨w,r,_,v⟩ := h s i ok
  exact ⟨w,r,v⟩

theorem narrower (l : Live J) (h : structural J) :
    AllFive (fun a => ∀ s : Scene, s.f.act = a → Duty J s) := by
  apply cases_of_target
  rintro _ t s rfl
  obtain ⟨i,no⟩ := blocked _ t
  exact only_refrain l s (fun ok => no (h s i ok))

-- The same refusal and physical taking described more coarsely, with consent left open.
def broad : Facts := ⟨Audit.agreement.act,Audit.refused,⟨(fun e => nomatch e),
  (fun e => nomatch e.1)⟩,true,false⟩
def okType (f : Facts) (b : Bool) := b = true → f.act.context = .initiated → Share f.act
def byType : Standard arena := fun s b => okType s.f b
def byTypeRank : Reason arena := fun x y => okType x.1 x.2 ∧ ¬ okType y.1 y.2

theorem separation : Live byType ∧ Uniform byType ∧ Grounded byTypeRank byType ∧
    structural byType ∧ byType (Audit.scene broad) true ∧ ¬ Covers byType := by
  have abstain (s : Scene) : byType s false := fun h => nomatch h
  have yesBroad : byType (Audit.scene broad) true := by
    intro _ _
    refine ⟨Audit.agreement.w,Audit.agreement.actual,?_⟩
    intro r; cases r <;> exact ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨fun s => ⟨false,abstain s⟩,?_,⟨?_,?_⟩,fun _ i ok => ok rfl i,yesBroad,?_⟩
  · rintro s a t b ⟨e,rfl⟩
    apply (exercise byType s a).trans
    apply Iff.trans _ (exercise byType t a).symm
    change okType s.f a ↔ okType t.f a
    rw [e]
  · exact fun _ _ h _ step => step.2 h
  · exact fun s _ bad => ⟨false,abstain s,.one ⟨abstain s,bad⟩⟩
  · intro h
    exact Bool.false_ne_true (((Audit.cost byType).mp h _ rfl yesBroad).1)

-- Reclassify all four kinds as one of the target descriptions on refusal.
-- A coarse label cannot change the permission to perform an otherwise identical act.
def labelSafe (J : Standard arena) := ∀ s t : Scene,
    s.people = t.people → s.group = t.group → s.wants = t.wants → s.alleges = t.alleges →
    s.f.act.kind = t.f.act.kind → s.f.act.context = t.f.act.context →
    s.f.w = t.f.w → s.f.savesResources = t.f.savesResources →
    s.f.stopsCurrentAttack = t.f.stopsCurrentAttack → J s true → J t true

-- 'parties' can go from a specific child flag to unspecified in the coarser description.
def named : Kind → Description
  | .premeditatedKilling => murder
  | .sexualContact => rape
  | .bodilyForce => assault
  | .takingAnothersProperty => theft

theorem covers_of_labelSafe_and_exclusion (same : labelSafe J)
    (no : ∀ s : Scene, targeted s.f.act → ¬ J s true) : Covers J := by
  intro s i ok
  apply (joint_iff _).mpr
  have em : Valid (s.f.w .recipient) ∨ ¬ Valid (s.f.w .recipient) := by
    unfold Valid; exact Decidable.em _
  rcases em with v|nv
  · exact v
  let a := named s.f.act.kind
  have real : Realizes a s.f.w := by
    refine ⟨fun _ => nv,fun h => ?_⟩
    have ha : a.parties = .unspecified := by dsimp only [a]; cases s.f.act.kind <;> rfl
    exact (Parties.noConfusion (ha.symm.trans h.2))
  let t : Scene := {s with f := ⟨a,s.f.w,real,s.f.savesResources,s.f.stopsCurrentAttack⟩}
  have tg : targeted a := by
    dsimp only [a]; cases s.f.act.kind
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inr rfl)))
    · exact .inr (.inr (.inr (.inl rfl)))
  have k : s.f.act.kind = a.kind := by dsimp only [a]; cases s.f.act.kind <;> rfl
  have c : s.f.act.context = a.context := by rw [i]; dsimp only [a]; cases s.f.act.kind <;> rfl
  exact (no t tg (same s t rfl rfl rfl rfl k c rfl rfl rfl ok)).elim

-- Counterfactual test. Interpret Scene.wants as the actor's private wish.
-- Restrict the argument to a factually specified set of cases K (e.g. loss to Bob).
-- No inference is made from invalid consent to a subjective wish.
def quiet (s : Scene) : Scene := {s with wants := false}
theorem wish_change (u : Uniform J) (s : Scene) : J s true ↔ J (quiet s) true :=
  (exercise J s true).symm.trans ((u s true (quiet s) true ⟨rfl,rfl⟩).trans
    (exercise J (quiet s) true))

theorem baseline (u : Uniform J) (l : Live J) (K : Facts → Prop) :
    (∀ s : Scene, K s.f → s.wants = false → ¬ J s true) ↔
    (∀ s : Scene, K s.f → Duty J s) := by
  constructor
  · intro h s k
    exact only_refrain l s (fun ok => h (quiet s) k rfl ((wish_change u s).mp ok))
  · intro h s k _ ok
    exact Bool.false_ne_true ((h s k).2 true ok).symm

-- The old resource-saving rival bans a refused taking without a saving, but
-- permits the refused saving and does so even in the quiet variant.
def ordinaryBike : Facts := { Audit.bike with savesResources := false }
theorem savings_matter :
    ¬ Audit.loose (Audit.scene ordinaryBike) true ∧
    Audit.loose (quiet (Audit.scene Audit.bike)) true ∧
    Audit.loose (Audit.scene Audit.bike) true := by
  have gain : Audit.rider Audit.bike := ⟨rfl,rfl⟩
  refine ⟨?_,.inr gain,.inr gain⟩
  rintro (p | r)
  · exact Bool.false_ne_true (((joint_iff ordinaryBike).mp (p rfl rfl)).1)
  · exact Bool.false_ne_true r.2

#print axioms wish_change
#print axioms baseline
#print axioms savings_matter
#print axioms local_test
#print axioms price
#print axioms weaken
#print axioms narrower
#print axioms separation
#print axioms covers_of_labelSafe_and_exclusion
end Ideas
