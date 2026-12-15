import Direct
import Bridge
set_option autoImplicit false
namespace Warrant.Scope
open Direct Direct.Universal

-- Extra case evidence is external: the old Facts do not say whether a
-- particular response was compelled or antecedently owed.
abbrev Tag := Scene → Prop
abbrev Menu := Scene → Bool → Prop
def yesOnly (x : Bool) := x = true
def independent (P : Menu) (s : Scene) := Owes (P s) yesOnly
def principle (C : Tag) (P : Menu) (J : Standard arena) := ∀ s : Scene,
  s.f.act.context = .initiated → C s → Link (J s true) (P s) yesOnly

def missing (s : Scene) := ¬ Valid (s.f.w .recipient)

theorem principle_of_covers {C : Tag} {P : Menu} {J : Standard arena}
    (sound : ∀ s, C s → missing s) (old : Covers J) : principle C P J := by
  intro s i c allowed
  exact (sound s c ((joint_iff _).mp (old s i allowed))).elim

theorem covers_of_principle {C : Tag} {P : Menu} {J : Standard arena}
    (scope : ∀ s : Scene, s.f.act.context = .initiated → missing s → C s)
    (noneDue : ∀ s : Scene, s.f.act.context = .initiated → missing s → ¬ independent P s)
    (h : principle C P J) : Covers J := by
  intro s i allowed
  apply (joint_iff _).mpr
  have dec : Valid (s.f.w .recipient) ∨ missing s := by
    unfold missing Valid; exact Decidable.em _
  exact dec.resolve_right (fun n => noneDue s i n (h s i (scope s i n) allowed))

theorem price (C : Tag) (P : Menu) (J : Standard arena)
    (sound : ∀ s, C s → missing s)
    (scope : ∀ s : Scene, s.f.act.context = .initiated → missing s → C s)
    (noneDue : ∀ s : Scene, s.f.act.context = .initiated → missing s → ¬ independent P s) :
    principle C P J ↔ Covers J := ⟨covers_of_principle scope noneDue,principle_of_covers sound⟩

-- Local transport to the exact previous target, not necessarily all of Covers.
theorem conditional_five {C : Tag} {P : Menu} {J : Standard arena}
    (liveJ : Live J) (h : principle C P J)
    (mapCase : ∀ s : Scene, targeted s.f.act → C s ∧ ¬ independent P s) :
    AllFive (fun a => ∀ s : Scene, s.f.act = a → Duty J s) := by
  apply cases_of_target
  rintro _ t s rfl
  obtain ⟨c,n⟩ := mapCase s t
  exact only_refrain liveJ s (fun l => n (h s (blocked _ t).1 c l))

-- Conservative scope stress test: count even ALL unauthorized bodily force
-- in its own kind as compulsion, but not the separate taking kind.
def narrow (s : Scene) := s.f.act.kind = .bodilyForce ∧ missing s
def openReply : Menu := fun _ _ => True

def accept (f : Facts) (x : Bool) := x = true → f.act.context = .initiated →
  f.act.kind = .bodilyForce → Valid (f.w .recipient)
def Jn : Standard arena := fun s x => accept s.f x
def rank : Reason arena := fun x y => accept x.1 x.2 ∧ ¬ accept y.1 y.2

theorem stop (f : Facts) : accept f false := fun e => (Bool.false_ne_true e).elim

theorem passes : UPB rank (report Jn) ∧ Complete (report Jn) := by
  constructor
  · apply reports (fun s => ⟨false,stop s.f⟩)
    · rintro s a t b ⟨e,rfl⟩
      apply (exercise Jn s a).trans
      apply Iff.trans _ (exercise Jn t a).symm
      change accept s.f a ↔ accept t.f a
      rw [e]
    · exact ⟨fun _ _ ok _ step => step.2 ok,
        fun s _ no => ⟨false,stop s.f,.one ⟨stop s.f,no⟩⟩⟩
  · intro s a
    have d : accept s.f a ∨ ¬ accept s.f a := by
      have ctx : Decidable (s.f.act.context = .initiated) := by
        cases s.f.act.context <;> first | exact .isTrue rfl | exact .isFalse (fun e => by cases e)
      have kind : Decidable (s.f.act.kind = .bodilyForce) := by
        cases s.f.act.kind <;> first | exact .isTrue rfl | exact .isFalse (fun e => by cases e)
      unfold accept Valid
      exact Decidable.em _
    exact d

def no : Decision := ⟨false,true,true,true⟩
def refused (k : Kind) (ctx : Context) : Scene :=
  ⟨⟨⟨k,ctx,.unspecified,.noValidConsent⟩,offer no,
    ⟨fun _ v => Bool.false_ne_true v.1,fun h => by cases h.2⟩,false,false⟩,
    ⟨.alice,.bob,by intro h; cases h⟩,false,true,true⟩
def bike := refused .takingAnothersProperty .initiated
def forceCase := refused .bodilyForce .initiated
def defense := refused .bodilyForce .defense

theorem gap :
    (∀ s, narrow s → missing s) ∧ (∀ s, ¬ independent openReply s) ∧
    principle narrow openReply Jn ∧ ¬ Covers Jn ∧
    bike.f.act = theft ∧ missing bike ∧ Jn bike true ∧
    narrow forceCase ∧ ¬ Jn forceCase true ∧ Jn defense true := by
  have take : Jn bike true := fun _ _ e => by cases e
  have ban : ¬ Jn forceCase true := fun h => Bool.false_ne_true (h rfl rfl rfl).1
  exact ⟨fun _ c => c.2,fun _ h => Bool.false_ne_true (h false trivial),
    fun _ i c l => (c.2 (l rfl i c.1)).elim,
    fun a => Bool.false_ne_true ((joint_iff _).mp (a bike rfl take)).1,
    rfl,fun h => Bool.false_ne_true h.1,take,⟨rfl,fun h => Bool.false_ne_true h.1⟩,
    ban,fun _ e => by cases e⟩

-- Even universal tagging does not supply absence of a duty. Stress test
-- only: response required in non-force kinds by stipulation, free otherwise.
def selective (s : Scene) (x : Bool) := s.f.act.kind ≠ .bodilyForce → x = true

theorem due_gap :
    (∀ s, ∃ x, selective s x) ∧ independent selective bike ∧
    ¬ independent selective forceCase ∧
    principle missing selective Jn ∧ missing bike ∧ Jn bike true ∧ ¬ Covers Jn := by
  have take : Jn bike true := fun _ _ e => by cases e
  refine ⟨fun _ => ⟨true,fun _ => rfl⟩,fun _ h => h (fun e => by cases e),
    fun h => Bool.false_ne_true (h false (fun e => (e rfl).elim)),?_,
    fun h => Bool.false_ne_true h.1,take,
    fun a => Bool.false_ne_true ((joint_iff _).mp (a bike rfl take)).1⟩
  exact fun _ i n l _ h => h (fun f => n (l rfl i f))
end Warrant.Scope
