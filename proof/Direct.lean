import Frame
/-! Same-act reconstruction. The normative choice is visible in Covers and,
for public rules, the choice of which strict comparisons count in P4. -/
set_option autoImplicit false
namespace Direct
open Universal

-- A single realization for both roles, NOT a different one per role.
def Share (a : Description) := ∃ w, Realizes a w ∧ ∀ r, Valid (w r)

-- Keep the actual recipient's decision fixed. The prospective initiator
-- may choose to undertake this exercise. No change of act or recipient facts.
def JointWith (counts : Decision → Prop) (f : Facts) :=
  ∃ w, Realizes f.act w ∧ w .recipient = f.w .recipient ∧ ∀ r, counts (w r)
abbrev Joint := JointWith Valid

def yes : Decision := ⟨true,true,true,true⟩
def offer (d : Decision) : World
  | .initiator => yes
  | .recipient => d

-- Cost audit: in this model there are no additional initiator barriers.
theorem joint_iff (f : Facts) : Joint f ↔ Valid (f.w .recipient) := by
  constructor
  · rintro ⟨w,_,eq,v⟩
    exact eq ▸ v .recipient
  · intro v
    refine ⟨offer (f.w .recipient), ⟨f.actual.1,f.actual.2⟩,rfl,?_⟩
    intro r
    cases r
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · exact v

-- No permission or ranking appears in the structural argument.
theorem blocked (a : Description) (t : targeted a) :
    a.context = .initiated ∧ ¬ Share a := by
  have ordinary (b : Description) (e : b.recipientFact = .noValidConsent) : ¬ Share b := by
    rintro ⟨w,real,v⟩
    exact real.1 e (v .recipient)
  rcases t with h|h|h|h|h <;> subst a
  · exact ⟨rfl,ordinary _ rfl⟩
  · exact ⟨rfl,ordinary _ rfl⟩
  · refine ⟨rfl,?_⟩
    rintro ⟨w,real,v⟩
    exact Bool.false_ne_true ((real.2 ⟨rfl,rfl⟩).symm.trans (v .recipient).2.2.2)
  · exact ⟨rfl,ordinary _ rfl⟩
  · exact ⟨rfl,ordinary _ rfl⟩

-- From the description alone to the actual case, still without a standard.
theorem blocked_joint (f : Facts) (t : targeted f.act) :
    f.act.context = .initiated ∧ ¬ Joint f := by
  obtain ⟨i, no⟩ := blocked _ t
  exact ⟨i, fun ⟨w, real, _, valid⟩ => no ⟨w, real, valid⟩⟩

-- Two plans: perform this intervention (true), or refrain (false).
-- Covers is the proposed moral bridge. It mentions none of the five labels.
def Covers (J : Standard arena) := ∀ s : Scene,
  s.f.act.context = .initiated → J s true → Joint s.f

def Duty (J : Standard arena) (s : Scene) :=
  J s false ∧ ∀ b : Bool, J s b → b = false

theorem only_refrain {J : Standard arena} (live : Live J) (s : Scene)
    (no : ¬ J s true) : Duty J s := by
  have all : ∀ b : Bool, J s b → b = false := by
    intro b h
    cases b with
    | false => rfl
    | true => exact False.elim (no h)
  obtain ⟨b,h⟩ := live s
  exact ⟨(all b h) ▸ h, all⟩

-- The authorization test (Covers) suffices for exclusion. The actual decision can block Joint
-- even when the description leaves consent open.
theorem exclude_of_no_joint {J : Standard arena} (cover : Covers J) (s : Scene)
    (i : s.f.act.context = .initiated) (no : ¬ Joint s.f) : ¬ J s true :=
  fun allowed => no (cover s i allowed)

theorem exclude {J : Standard arena} (cover : Covers J) (s : Scene)
    (i : s.f.act.context = .initiated) (no : ¬ Share s.f.act) : ¬ J s true := by
  apply exclude_of_no_joint cover s i
  rintro ⟨w,r,_,v⟩
  exact no ⟨w,r,v⟩

theorem exclude_target {J : Standard arena} (cover : Covers J) (s : Scene)
    (t : targeted s.f.act) : ¬ J s true := by
  obtain ⟨i, no⟩ := blocked_joint s.f t
  exact exclude_of_no_joint cover s i no

theorem cases_of_target {P : Description → Prop} (h : ∀ a, targeted a → P a) :
    AllFive P :=
  ⟨⟨h _ (.inl rfl), h _ (.inr (.inl rfl)), h _ (.inr (.inr (.inl rfl))),
    h _ (.inr (.inr (.inr (.inl rfl))))⟩, h _ (.inr (.inr (.inr (.inr rfl))))⟩

/-- Main conditional theorem for any standard. No completeness or ranking needed. -/
theorem five {J : Standard arena} (live : Live J) (cover : Covers J) :
    AllFive (fun a => ∀ s : Scene, s.f.act = a → Duty J s) := by
  apply cases_of_target
  rintro _ t s rfl
  exact only_refrain live s (exclude_target cover s t)

/-! Rule-level UPB, using the original abstract test.
P4 choice: a passing plan decisively outranks a failing one. Abstention
exercises no intervention. Outside initiation the test abstains from
ranking; a tie is not a general moral defense of either plan. -/
def Pass (f : Facts) (b : Bool) :=
  b = true → f.act.context = .initiated → Joint f

def prefer : Reason arena := fun x y => Pass x.1 x.2 ∧ ¬ Pass y.1 y.2
def standard : Standard arena := fun s b => Pass s.f b

theorem refrain (f : Facts) : Pass f false :=
  fun h => False.elim (Bool.false_ne_true h)
theorem live : Live standard := fun s => ⟨false,refrain s.f⟩
theorem cover : Covers standard := fun _ i allowed => allowed rfl i

theorem exercise (J : Standard arena) (s : Scene) (b : Bool) :
    May J s b ↔ J s b := by
  constructor
  · rintro ⟨_,ok,rfl⟩; exact ok
  · exact fun ok => ⟨b,ok,rfl⟩

theorem uniform : Uniform standard := by
  rintro s a t b ⟨eq,rfl⟩
  apply (exercise standard s a).trans
  apply Iff.trans _ (exercise standard t a).symm
  change Pass s.f a ↔ Pass t.f a
  rw [eq]

theorem ranked : Grounded prefer standard := by
  constructor
  · exact fun _ _ accepted _ step => step.2 accepted
  · exact fun s _ miss => ⟨false,refrain s.f,.one ⟨refrain s.f,miss⟩⟩

-- The named rule is partial. It bans performing exactly the five types;
-- it does not pronounce on treatment in emergencies or defensive force.
def bans : Rule arena := fun s q answer =>
  targeted s.f.act ∧ q = true ∧ answer = false

theorem upb : UPB prefer bans := by
  refine ⟨standard, live, uniform, ranked, ?_, ?_⟩
  · exact fun _ _ h => False.elim (Bool.noConfusion h.2.2)
  · rintro s _ ⟨t,rfl,_⟩ may
    obtain ⟨i,no⟩ := blocked _ t
    exact exclude cover s i no ((exercise _ s true).mp may)

-- More generally: any comparison giving abstention decisive priority
-- over every failed initiation forces the same five answers.
def Priority (B : Reason arena) := ∀ f : Facts,
  f.act.context = .initiated → ¬ Joint f → B (f,false) (f,true)

theorem priority : Priority prefer :=
  fun f i no => ⟨refrain f, fun pass => no (pass rfl i)⟩

theorem forces {B : Reason arena} (p : Priority B) {R : Rule arena}
    (u : UPB B R) (s : Scene) (t : targeted s.f.act) : ¬ R s true true := by
  rintro grant
  obtain ⟨J,_,_,gr,h⟩ := u
  have ok := (exercise J s true).mp (h.1 s true grant)
  obtain ⟨i,no⟩ := blocked _ t
  apply gr.1 s true ok false
  apply p s.f i
  rintro ⟨w,r,_,v⟩
  exact no ⟨w,r,v⟩

theorem verdicts {B : Reason arena} (p : Priority B) {R : Rule arena}
    (u : UPB B R) (total : Complete R) :
    AllFive (fun a => ∀ s : Scene, s.f.act = a → R s true false) := by
  apply cases_of_target
  rintro _ t s rfl
  exact (total s true).resolve_left (forces p u s t)

/-- Not vacuous: one complete public code reports all of these decisions. -/
def report (J : Standard arena) : Rule arena := fun s b answer =>
  match answer with
  | true => J s b
  | false => ¬ J s b

theorem reports {B : Reason arena} {J : Standard arena} (l : Live J)
    (u : Uniform J) (g : Grounded B J) : UPB B (report J) :=
  ⟨J,l,u,g,fun s b h => (exercise J s b).mpr h,
    fun s b h may => h ((exercise J s b).mp may)⟩

theorem complete : Complete (report standard) := by
  intro s b
  cases b with
  | false => exact .inl (refrain s.f)
  | true =>
    cases e : s.f.act.context with
    | defense | emergency => exact .inl (fun _ h => False.elim (by cases e.symm.trans h))
    | initiated =>
      have v : Valid (s.f.w .recipient) ∨ ¬ Valid (s.f.w .recipient) := by
        unfold Valid; exact Decidable.em _
      exact v.imp (fun y _ _ => (joint_iff s.f).mpr y)
        (fun n pass => n ((joint_iff s.f).mp (pass rfl e)))

theorem result : UPB prefer (report standard) ∧ Complete (report standard) ∧
    AllFive (fun a => ∀ s : Scene, s.f.act = a → report standard s true false) :=
  ⟨reports live uniform ranked,complete,verdicts priority (reports live uniform ranked) complete⟩

end Direct
