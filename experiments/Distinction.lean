set_option autoImplicit false
namespace Benefit
/- A matched comparison. The reference is the same time and background
with the tested operation omitted, NOT the best outcome and not a moral right.
'Object' here means expressly opposed and unwanted, not merely unasked. -/
structure Trial (X : Type) where
  result : Bool → X
  opposed : X → Prop
  performed : Bool

def Imposes {X : Type} (t : Trial X) := t.performed = true ∧
  t.opposed (t.result true) ∧ t.result true ≠ t.result false

-- With a fixed subject and effect, probe a separate input for cooperation.
structure Process (X : Type) where
  benefit : Bool → Bool → Bool
  effect : Bool → Bool → X
  opposed : X → Prop
  requested : Bool

def Fails {X : Type} (p : Process X) (help op : Bool) :=
  p.requested = true ∧ p.benefit help op = false

def test {X : Type} (p : Process X) (help op : Bool) : Trial X :=
  ⟨p.effect help,p.opposed,op⟩

def CouldSupply {X : Type} (p : Process X) (op : Bool) :=
  p.benefit false op = false ∧ p.benefit true op = true

-- The requested contribution can make a real difference even when it is
-- not a difference to the separate subject matter of the intervention.
theorem separate {X : Type} (p : Process X) (want : p.requested = true)
    (supply : ∀ op, CouldSupply p op)
    (independent : ∀ op, p.effect true op = p.effect false op)
    (change : p.effect false true ≠ p.effect false false)
    (against : p.opposed (p.effect false true)) (h x : Bool) :
    (Fails p h x ↔ h = false) ∧ (Imposes (test p h x) ↔ x = true) ∧
    p.benefit false x ≠ p.benefit true x ∧ p.effect true x = p.effect false x := by
  obtain ⟨miss,hit⟩ := supply x
  refine ⟨?_,?_,fun e => Bool.false_ne_true (miss.symm.trans (e.trans hit)),independent x⟩
  · constructor
    · intro fail
      cases h
      · rfl
      · exact (Bool.false_ne_true (fail.2.symm.trans hit)).elim
    · rintro rfl; exact ⟨want,miss⟩
  · refine ⟨fun a => a.1,fun e => ⟨e,?_,?_⟩⟩
    · change p.opposed (p.effect h true)
      cases h
      · exact against
      · rw [independent]; exact against
    · change p.effect h true ≠ p.effect h false
      cases h
      · exact change
      · rw [independent,independent]; exact change

-- Example: a requested lift and an independent train reservation. The
-- reference booking may also lapse independently of the actor. The operation
-- is the actor submitting a cancellation; it may have no effect.
structure Background where
  booked : Bool
  lapses : Bool
  objects : Bool
  due : Bool

structure Plan where
  lift : Bool
  cancel : Bool

def keeps (s : Background) (x : Bool) := s.booked && !s.lapses && !x

def travel (s : Background) : Process Bool :=
  ⟨fun h _ => h,fun _ x => keeps s x,fun kept => s.objects = true ∧ kept = false,true⟩

def miss (s : Background) (a : Plan) := Fails (travel s) a.lift a.cancel
def impose (s : Background) (a : Plan) := Imposes (test (travel s) a.lift a.cancel)
def ordinary : Background := ⟨true,false,true,false⟩
def decline : Plan := ⟨false,false⟩
def obstruct : Plan := ⟨false,true⟩
def drive : Plan := ⟨true,false⟩
def bothActs : Plan := ⟨true,true⟩

theorem loss_test (s : Background) (a : Plan) : impose s a ↔
    a.cancel = true ∧ s.objects = true ∧ keeps s false = true := by
  have lost : keeps s true = false := by unfold keeps; exact Bool.and_false _
  constructor
  · rintro ⟨sent,⟨obj,_⟩,diff⟩
    refine ⟨sent,obj,?_⟩
    cases e : keeps s false with
    | true => rfl
    | false => exact (diff (lost.trans e.symm)).elim
  · rintro ⟨sent,obj,held⟩
    exact ⟨sent,⟨obj,lost⟩,fun e => Bool.false_ne_true (lost.symm.trans (e.trans held))⟩

theorem independent_axes (a : Plan) : (miss ordinary a ↔ a.lift = false) ∧
    (impose ordinary a ↔ a.cancel = true) := by
  have r := separate (travel ordinary) rfl (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl)
    Bool.false_ne_true ⟨rfl,rfl⟩ a.lift a.cancel
  exact ⟨r.1,r.2.1⟩

theorem four_cases :
    (miss ordinary decline ∧ ¬ impose ordinary decline) ∧
    (miss ordinary obstruct ∧ impose ordinary obstruct) ∧
    (¬ miss ordinary bothActs ∧ impose ordinary bothActs) ∧
    (¬ miss ordinary drive ∧ ¬ impose ordinary drive) := by
  have f (a : Plan) := (independent_axes a).1
  have i (a : Plan) := (independent_axes a).2
  exact ⟨⟨(f _).mpr rfl,fun h => Bool.false_ne_true ((i _).mp h)⟩,
    ⟨(f _).mpr rfl,(i _).mpr rfl⟩,⟨fun h => Bool.false_ne_true ((f _).mp h).symm,(i _).mpr rfl⟩,
    ⟨fun h => Bool.false_ne_true ((f _).mp h).symm,fun h => Bool.false_ne_true ((i _).mp h)⟩⟩

-- Even a record of the initial booking, both attitudes, both actual inputs
-- and both final outcomes can omit the relevant alternative history.
def observed (s : Background) (a : Plan) :=
  (s.booked,(travel s).requested,s.objects,s.due,a.lift,a.cancel,
    (travel s).benefit a.lift a.cancel,keeps s a.cancel)

def lapsed := {ordinary with lapses := true}

theorem same_record : observed lapsed obstruct = observed ordinary obstruct ∧
    ¬ impose lapsed obstruct ∧ impose ordinary obstruct :=
  ⟨rfl,fun h => Bool.false_ne_true ((loss_test _ _).mp h).2.2,four_cases.2.1.2⟩

theorem incomplete_record : ¬ ∃ classify : (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) → Prop,
    ∀ s a, classify (observed s a) ↔ impose s a := by
  rintro ⟨c,right⟩
  exact same_record.2.1 ((right lapsed obstruct).mp ((right ordinary obstruct).mpr same_record.2.2))

-- Holding the actual loss fixed, the affected person's answer matters.
theorem no_objection : keeps {ordinary with objects := false} true = keeps ordinary true ∧
    ¬ impose {ordinary with objects := false} obstruct :=
  ⟨rfl,fun h => Bool.false_ne_true ((loss_test _ _).mp h).2.1⟩
end Benefit
