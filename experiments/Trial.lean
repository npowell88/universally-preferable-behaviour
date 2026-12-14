import Criteria
/- A single small menu used throughout, with two assignments of the two
   people to roles. An act is an entire option in one decision, not a
   complete biography. No act is defined as wrong. -/
set_option autoImplicit false
namespace Trial
open Universal Practical Criteria
inductive Act where
  | refrain       -- neither act, accurate record
  | gift          -- voluntary transfer, accurate record
  | murder        -- intentional premeditated non-defensive killing, accurate record
  | theft         -- taking from the stipulated rightful holder, accurate record
  | falseRecord   -- neither act, falsified record
open Act

def M (a : Act) := a = murder
def T (a : Act) := a = theft
def opposedCase (a : Act) := M a ∨ T a
def avoids (a : Act) := ¬ M a ∧ ¬ T a

-- The shorter account’s role test is interpreted here for the opposed instances.
-- The event and both roles' choices refer to this very occurrence.
inductive Role where | actor | affected
open Role
abbrev Scene := Act × (Role → Act)
def frameFor (barrier : Act → Prop) : Necessity.Frame Act Scene Role :=
  ⟨fun a w => w.1 = a ∧ w.2 actor = a ∧ (barrier a → w.2 affected ≠ a),
   fun b w r => w.2 r = b⟩
abbrev frame := frameFor opposedCase

theorem can_occur (a : Act) : ∃ w, frame.realizes a w := by
  refine ⟨(a,fun r => match r with | actor => a | affected => refrain),rfl,rfl,?_⟩
  change opposedCase a → refrain ≠ a
  intro bad eq
  subst a
  rcases bad with m | t
  · cases m
  · cases t

theorem willing_iff (barrier : Act → Prop) (a : Act) :
    Necessity.Joint (frameFor barrier) a ↔ ¬ barrier a := by
  constructor
  · rintro ⟨w,real,all⟩ opp
    exact real.2.2 opp (all affected)
  · intro no
    exact ⟨(a,fun _ => a),⟨rfl,rfl,fun opp => False.elim (no opp)⟩,fun _ => rfl⟩

theorem profile : ¬ Necessity.Joint frame murder ∧ ¬ Necessity.Joint frame theft ∧
    Necessity.Joint frame refrain ∧ Necessity.Joint frame gift ∧
    Necessity.Joint frame falseRecord := by
  refine ⟨fun h => (willing_iff _ _).mp h (.inl rfl),
    fun h => (willing_iff _ _).mp h (.inr rfl),?_,?_,?_⟩
  all_goals
    apply (willing_iff _ _).mpr
    rintro (m|t)
    · cases m
    · cases t

-- Removing the opposed-recipient condition, while keeping the event
-- labels fixed, changes which witnesses are possible. This is not a
-- moral license or an empirical claim about any particular recipient.
theorem scope_check : Necessity.Joint (frameFor T) murder ∧
    Necessity.Joint (frameFor M) theft := by
  constructor
  · exact (willing_iff T murder).mpr (fun h => Act.noConfusion h)
  · exact (willing_iff M theft).mpr (fun h => Act.noConfusion h)

-- Coverage is a NECESSARY condition, not the claim that all acts that
-- can be willed must be allowed. Test its exact price in this menu.
theorem coverage_cost (P : Act → Prop) :
    Necessity.Covers frame P ↔ (¬ P murder ∧ ¬ P theft) := by
  constructor
  · intro h
    exact ⟨fun y => profile.1 (h _ y),fun y => profile.2.1 (h _ y)⟩
  · rintro ⟨noM,noT⟩ a h
    apply (willing_iff _ _).mpr
    rintro (m|t)
    · exact noM (m ▸ h)
    · exact noT (t ▸ h)

theorem duty_if_covered {P : Act → Prop} (live : ∃ a, P a) (c : Necessity.Covers frame P) :
    Duty P avoids ∧ ∃ a, P a ∧ Necessity.Joint frame a ∧ avoids a := by
  apply both_duties (M := M) (T := T) live c
  · intro a m
    exact fun h => (willing_iff _ _).mp h (.inl m)
  · intro a t
    exact fun h => (willing_iff _ _).mp h (.inr t)

-- All plans have an accurate record except the explicit falseRecord
-- option. The only change in the stricter code is an additional test.
def accurate : Act → Bool | falseRecord => false | _ => true
def restraint : Act → Bool | murder | theft => false | _ => true

def world : Arena := ⟨Bool,Act,fun _ => Act,Act,fun _ p => p,
    fun _ a p => p = a,fun _ a _ b => a = b⟩
def checks (extra : Bool) : Tests world Bool := fun a i =>
  if i then accurate a else if extra then restraint a else true

def answer (extra : Bool) (a : Act) :=
  if extra then (accurate a && restraint a) else accurate a
abbrev rule (extra : Bool) : Rule world := fun _ a v => answer extra a = v
abbrev valid (extra : Bool) (a : Act) := answer extra a = true

theorem matched : Matched world := by
  intro s a t b same
  change a = b at same
  subst b
  exact ⟨fun p => ⟨p,rfl,Iff.rfl⟩,fun p => ⟨p,rfl,Iff.rfl⟩⟩

theorem fixed (d : Bool) : Claims.Public (rule d) ∧ ∀ s, Claims.Correction (rule d) s := by
  have h : Claims.Public (rule d) := ⟨fun _ => answer d,fun _ _ _ => Iff.rfl,
    fun _ _ _ _ eq => congrArg (answer d) eq⟩
  exact ⟨h,fun s => Claims.correction h s refrain⟩

theorem possible (d : Bool) : Live (Practical.Joint (checks d)) := by
  intro s
  refine ⟨refrain,?_⟩
  intro i
  cases i <;> cases d <;> rfl

theorem certified (d : Bool) : Certificates (checks d) (rule d) := by
  constructor
  · intro s a yes
    refine ⟨a,rfl,?_⟩
    intro i
    change answer d a = true at yes
    cases d <;> cases a <;> cases i <;> first | rfl | cases yes
  · intro s a no
    have test : ∃ i, checks d a i = false := by
      change answer d a = false at no
      cases d <;> cases a <;> first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩ | cases no
    obtain ⟨i,bad⟩ := test
    obtain ⟨p,ok⟩ := possible d s
    refine ⟨i,⟨p,ok i⟩,?_⟩
    intro q act good
    change q = a at act
    subst q
    exact Bool.false_ne_true (bad.symm.trans good)

def Passes (d : Bool) := Claims.Public (rule d) ∧ Matched world ∧ Exchange (checks d) ∧
    Live (Practical.Joint (checks d)) ∧ Claims.P3 (checks d) (rule d) ∧
    Claims.P4 (checks d) (rule d) ∧ Complete (rule d) ∧
    UPB (Better (checks d)) (rule d) ∧ SameVerdicts (rule d)

theorem valid_rule (d : Bool) : UPB (Better (checks d)) (rule d) :=
  (combined (from_matched matched _) (possible d) (V := Certificates (checks d))
     (fun _ h => h)).2.1 _ (certified d)

theorem passes (d : Bool) : Passes d := by
  have f := (fixed d).1
  have x := Claims.consequences f
  have c := Claims.packing.mp (certified d)
  exact ⟨f,matched,from_matched matched _,possible d,c.1,c.2,x.1,valid_rule d,x.2.1⟩

-- Both roles can report the entire rule correctly and will an allowed
-- choice, even in a realization of each contested exercise. Not the
-- same as both willing the choice that actually occurs.
def report (d : Bool) : Role → Act → Bool := fun _ => answer d

theorem motivated (d : Bool) : Necessity.Accurate (valid d) (report d) ∧
    Necessity.Ideal frame (valid d) (report d) ∧
    Necessity.Exercisable frame (valid d) (report d) := by
  have exercise : Necessity.Exercisable frame (valid d) (report d) := by
    intro a good
    let w : Scene := (a,fun r => match r with | actor => a | affected => refrain)
    have real : frame.realizes a w := by
      refine ⟨rfl,rfl,?_⟩
      change opposedCase a → refrain ≠ a
      intro opp e
      subst a
      rcases opp with m | t
      · cases m
      · cases t
    refine ⟨w,real,?_⟩
    intro r
    cases r with
    | actor => exact ⟨a,good,rfl⟩
    | affected => exact ⟨refrain,by cases d <;> rfl,rfl⟩
  have ok : valid d refrain := by cases d <;> rfl
  obtain ⟨w,real,mot⟩ := exercise refrain ok
  exact ⟨fun _ _ => Iff.rfl,⟨refrain,w,ok,real,mot⟩,exercise⟩

-- Strong objection to a mere optionality example: can a mandatory act
-- pass the older test as well? With this frame and ANY single compliant
-- option, ideal compliance is precisely the extra joint-willing premise.
theorem unique_cost {P : Act → Prop} {v : Role → Act → Bool} {a : Act}
    (correct : Necessity.Accurate P v) (unique : Necessity.Required P a) :
    Necessity.Ideal frame P v ↔ avoids a := by
  refine (Necessity.ideal_cost correct unique).trans ((willing_iff _ _).trans ?_)
  constructor
  · exact fun n => ⟨fun h => n (.inl h),fun h => n (.inr h)⟩
  · rintro ⟨m,t⟩ (h|h)
    · exact m h
    · exact t h

-- Strong countermodel: all four premises, an actual ban and a willing
-- abstention. Each disputed act fails the role test and is optional.
theorem countermodel : Passes false ∧ (∀ s, Claims.Correction (rule false) s) ∧
    (∀ s, rule false s falseRecord false) ∧
    MustPass frame (valid false) ∧ Necessity.Fits frame (valid false) ∧
    valid false refrain ∧ Necessity.Joint frame refrain ∧
    ¬ Necessity.Joint frame murder ∧ ¬ Necessity.Joint frame theft ∧
    Optional (valid false) murder ∧ Optional (valid false) theft ∧
    ¬ Necessity.Covers frame (valid false) ∧ ¬ Duty (valid false) avoids := by
  have hm := motivated false
  refine ⟨passes false,(fixed false).2,fun _ => rfl,
    fun _ h => Necessity.required_joint hm.1 hm.2.1 h,
    ⟨refrain,rfl,profile.2.2.1⟩,rfl,profile.2.2.1,profile.1,profile.2.1,
    ⟨rfl,refrain,rfl,fun h => Act.noConfusion h⟩,
    ⟨rfl,refrain,rfl,fun h => Act.noConfusion h⟩,?_,?_⟩
  · exact fun h => profile.1 (h murder rfl)
  · exact fun h => (h.2 murder rfl).1 rfl

-- Interpret 'X is UPB' as a command to choose X (ban all other
-- outcomes), versus a bare permission for X. No switch of B in this test.
def command (a : Act) : Rule world := fun _ b v => b ≠ a ∧ v = false
abbrev cmp := Better (checks false)

theorem no_command (a : Act) (diff : refrain ≠ a) : ¬ UPB cmp (command a) := by
  intro h
  have yes : rule false false refrain true := rfl
  have no : command a false refrain false := ⟨diff,rfl⟩
  exact (RuleTest.clash h no) (RuleTest.can_grant (valid_rule false) yes)

theorem optional_at_rule_level : ¬ UPB cmp (command murder) ∧ ¬ UPB cmp (command theft) ∧
    (∀ s, UPB cmp (RuleTest.grant world s refrain) ∧ UPB cmp (RuleTest.grant world s murder) ∧
      UPB cmp (RuleTest.grant world s theft)) ∧
    ¬ UPB cmp (RuleTest.abstain world murder theft) := by
  refine ⟨no_command _ (fun h => Act.noConfusion h),no_command _ (fun h => Act.noConfusion h),
    fun _ => ⟨RuleTest.can_grant (valid_rule false) rfl,RuleTest.can_grant (valid_rule false) rfl,
      RuleTest.can_grant (valid_rule false) rfl⟩,?_⟩
  exact fun h => ((RuleTest.negative_iff (valid_rule false) murder theft).mp h false).1
    (RuleTest.can_grant (valid_rule false) rfl)

-- The alternative is consistent and nonempty. It is NOT a derivation
-- of the extra restraint test from either record accuracy or impartiality.
theorem positive : Passes true ∧ Necessity.Covers frame (valid true) ∧
    Duty (valid true) avoids ∧ valid true gift ∧ valid true refrain ∧
    (¬ valid true falseRecord ∧ Necessity.Joint frame falseRecord) ∧
    UPB (Better (checks true)) (RuleTest.abstain world murder theft) := by
  have c := (coverage_cost (valid true)).mpr ⟨Bool.false_ne_true,Bool.false_ne_true⟩
  refine ⟨passes true,c,(duty_if_covered (P := valid true) ⟨refrain,rfl⟩ c).1,rfl,rfl,
    ⟨Bool.false_ne_true,profile.2.2.2.2⟩,?_⟩
  apply RuleTest.weaker (valid_rule true)
  rintro _ _ _ ⟨(rfl|rfl),rfl⟩ <;> rfl
end Trial
