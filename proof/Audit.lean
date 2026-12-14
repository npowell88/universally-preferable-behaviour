import Direct
set_option autoImplicit false
namespace Direct.Audit
open Universal

-- First check opposition in its own right, with a psychological will
-- profile that is NOT defined as a decision or as valid authorization.
abbrev Wishes := Role → Bool
-- A possible realization fixes the recipient's opposition to performance.
-- The initiator can want either outcome. All roles concern the same plan.
def Willable (b : Bool) := ∃ w : Wishes, w .recipient = false ∧ ∀ r, w r = b

theorem contrast : ¬ Willable true ∧ Willable false := by
  constructor
  · rintro ⟨w,n,h⟩; exact Bool.false_ne_true (n.symm.trans (h .recipient))
  · exact ⟨fun _ => false,rfl,fun _ => rfl⟩

theorem opposed {allowed : Bool → Prop} (one : ∃ b, allowed b)
    (each : ∀ b, allowed b → Willable b) : allowed false ∧ ¬ allowed true := by
  have no := fun h => contrast.1 (each true h)
  obtain ⟨b,h⟩ := one
  cases b with
  | false => exact ⟨h,no⟩
  | true => exact False.elim (no h)

-- The additional strength of coverage in the publication vocabulary.
theorem cost (J : Standard arena) : Covers J ↔
    ∀ s : Scene, s.f.act.context = .initiated → J s true → Valid (s.f.w .recipient) :=
  ⟨fun c s i h => (joint_iff s.f).mp (c s i h),
   fun c s i h => (joint_iff s.f).mpr (c s i h)⟩

def scene (f : Facts) : Scene := ⟨f,⟨.alice,.bob,fun h => nomatch h⟩,false,true,false⟩
def refused := offer { yes with assent := false }
def bike : Facts := ⟨theft,refused,⟨fun _ h => Bool.false_ne_true h.1,
  fun h => nomatch h.1⟩,true,false⟩
def agreement : Facts := ⟨{theft with recipientFact := .open},offer yes,
  ⟨(fun h => nomatch h),fun h => nomatch h.1⟩,true,false⟩
def defense : Facts := ⟨{assault with context := .defense},refused,
  ⟨fun _ h => Bool.false_ne_true h.1,fun h => nomatch h.1⟩,false,true⟩
def child : Facts := ⟨childSexualAbuse,offer {yes with capable := false},
  ⟨(fun h => nomatch h),fun _ => rfl⟩,false,false⟩

theorem realized : AllFive (fun a => ∃ f : Facts, f.act = a) := by
  refine ⟨⟨⟨⟨murder,refused,?_,false,false⟩,rfl⟩,⟨⟨rape,refused,?_,false,false⟩,rfl⟩,
    ⟨child,rfl⟩,⟨⟨assault,refused,?_,false,false⟩,rfl⟩⟩,⟨bike,rfl⟩⟩
  all_goals exact ⟨fun _ h => Bool.false_ne_true h.1,fun h => nomatch h.2⟩

theorem assent_is_weaker : JointWith (fun d => d.assent = true) child ∧ ¬ Joint child := by
  refine ⟨⟨child.w,child.actual,rfl,?_⟩,?_⟩
  · intro r; cases r <;> rfl
  · intro j
    exact Bool.false_ne_true ((joint_iff child).mp j).2.2.2

theorem controls : Duty standard (scene bike) ∧ standard (scene agreement) true ∧
    standard (scene agreement) false ∧ standard (scene defense) true ∧
    standard (scene defense) false ∧ ¬ Joint defense := by
  refine ⟨(five live cover).2 (scene bike) rfl,?_,refrain _,?_,refrain _,?_⟩
  · exact fun _ _ => (joint_iff agreement).mpr ⟨rfl,rfl,rfl,rfl⟩
  · exact fun _ h => nomatch h
  · exact fun j => Bool.false_ne_true ((joint_iff defense).mp j).1

-- Rival: keep the same record and roles. Relax the standard just for
-- resource-saving takings. Still requires a passing plan somewhere per case.
def rider (f : Facts) := f.act.kind = .takingAnothersProperty ∧ f.savesResources = true
def loose : Standard arena := fun s b => Pass s.f b ∨ rider s.f
def weak (J : Standard arena) := ∀ s : Scene, ∃ b : Bool, J s b ∧ Pass s.f b

theorem rival : Live loose ∧ Uniform loose ∧ weak loose ∧
    loose (scene bike) true ∧ loose (scene bike) false ∧
    ¬ loose (scene child) true ∧ ¬ Covers loose ∧ ¬ UPB prefer (report loose) := by
  have take : loose (scene bike) true := .inr ⟨rfl,rfl⟩
  refine ⟨fun s => ⟨false,.inl (refrain s.f)⟩,?_,
    fun s => ⟨false,.inl (refrain s.f),refrain s.f⟩,take,.inl (refrain bike),?_,?_,?_⟩
  · rintro s a t b ⟨e,rfl⟩
    apply (exercise loose s a).trans
    apply Iff.trans _ (exercise loose t a).symm
    change (Pass s.f a ∨ rider s.f) ↔ (Pass t.f a ∨ rider t.f)
    rw [e]
  · rintro (p|h)
    · exact assent_is_weaker.2 (p rfl rfl)
    · exact nomatch h.1
  · intro c; exact Bool.false_ne_true (((cost loose).mp c (scene bike) rfl take).1)
  · intro h
    exact forces priority h (scene bike) (.inr (.inr (.inr (.inr rfl)))) take

-- Conversely, under its OWN (different) ordering this rival passes the
-- abstract rule-level test. Uniformity plus an unspecified ranking is weak.
def loosePrefer : Reason arena := fun x y =>
  (Pass x.1 x.2 ∨ rider x.1) ∧ ¬ (Pass y.1 y.2 ∨ rider y.1)
theorem changed_ranking : UPB loosePrefer (report loose) ∧ ¬ Priority loosePrefer := by
  have ride : rider bike := ⟨rfl,rfl⟩
  constructor
  · apply reports rival.1 rival.2.1
    exact ⟨fun _ _ ok _ step => step.2 ok,
      fun s _ bad => ⟨false,.inl (refrain s.f),.one ⟨.inl (refrain s.f),bad⟩⟩⟩
  · intro p
    have n : ¬ Joint bike := fun j => Bool.false_ne_true ((joint_iff bike).mp j).1
    exact (p bike rfl n).2 (.inr ride)

end Direct.Audit
