import Workshop
set_option autoImplicit false
namespace Reply
open Liberty Challenge

-- The adverse party personally answers YES about a permission and NO to
-- the action. This very policy is the subject of public correction. Its
-- acceptance test and the actors' attitudes are different relations.
theorem distinction (fee r : Bool) :
    let k := key (check fee)
    let c := panel k true
    Recheck c ∧ Coherent c ∧ Weight c ∧ Shared c ∧ Full (check fee) ∧
    (∀ person p, Backed c person p true ↔ allowed fee p) ∧
    Backed c (!r) (solo r) true ∧ Criteria.Optional (allowed fee) (solo r) ∧
    (∃ w, scene.realizes (solo r) w ∧ ¬ scene.wills (solo r) w (!r)) ∧
    ¬ Necessity.Joint scene (solo r) := by
  obtain ⟨re,co,ok⟩ := panels (key (check fee)) true
  obtain ⟨full,_,opt,_⟩ := rival fee
  obtain ⟨⟨w,real⟩,fail⟩ := realized r
  exact ⟨re,co,weighted _,correction re co (weighted _) (ok r (solo r)),full,
    fun _ _ => ⟨fun h => h.elim (fun _ e => e.symm),fun h => ⟨(),h.symm⟩⟩,
    ⟨(),(opt r).1.symm⟩,opt r,⟨w,real,(real.2 r (by cases r <;> rfl)).2⟩,fail⟩

-- A refusal prevents a new cooperative project without changing the
-- requester's ability to transmit either answer on an existing channel.
-- A diversion interrupts that existing channel even with cooperation fixed.
structure Event where
  agreesToHelp : Bool
  diverted : Bool

def send (e : Event) (b : Bool) : Option Bool := if e.diverted then none else some b
def project (e : Event) := e.agreesToHelp = true ∧ ∃ b, send e b = some b
def controls (e : Event) := ∀ b : Bool, ∃ signal, send e signal = some b

theorem asymmetry : project ⟨true,false⟩ ∧ ¬ project ⟨false,false⟩ ∧
    ¬ project ⟨true,true⟩ ∧ controls ⟨false,false⟩ ∧ ¬ controls ⟨true,true⟩ ∧
    (∀ b, send ⟨false,false⟩ b = send ⟨true,false⟩ b) := by
  refine ⟨⟨rfl,true,rfl⟩,fun h => Bool.false_ne_true h.1,?_,fun b => ⟨b,rfl⟩,?_,fun _ => rfl⟩
  · rintro ⟨_,b,h⟩; cases h
  · intro h; obtain ⟨b,eq⟩ := h true; cases eq

-- The conduct bridge is an outstanding demand for THIS answer from THIS
-- respondent after any licensed move; it is NOT part of the correction rule.
theorem protection {P : Event → Prop} {owed : Event → Prop} (answer : Bool)
    (persists : ∀ e, P e → owed e)
    (ability : ∀ e, owed e → ∃ b, send e b = some answer) :
    ∀ help, ¬ P ⟨help,true⟩ := by
  intro help good
  obtain ⟨b,h⟩ := ability _ (persists _ good)
  cases h

theorem protection_cost (P : Event → Prop) (answer : Bool) :
    (∃ owed : Event → Prop, (∀ e, P e → owed e) ∧
      (∀ e, owed e → ∃ b, send e b = some answer)) ↔ ∀ help, ¬ P ⟨help,true⟩ := by
  constructor
  · rintro ⟨_,a,b⟩; exact protection answer a b
  · intro ban
    refine ⟨fun e => e.diverted = false,?_,?_⟩
    · rintro ⟨help,d⟩ yes
      cases d
      · rfl
      · exact False.elim (ban help yes)
    · intro e h; refine ⟨answer,?_⟩; unfold send; rw [h]; rfl

-- Precise limit: under the simple channel model, one can privilege
-- access to the correct output without protecting control of the reply.
theorem substitution (correct : Bool) :
    ∃ channel : Bool → Option Bool, (∃ b, channel b = some correct) ∧
      ¬ (∀ v, ∃ b, channel b = some v) := by
  refine ⟨fun _ => some correct,⟨true,rfl⟩,?_⟩
  intro both
  obtain ⟨_,eq⟩ := both (!correct)
  have e : correct = (!correct) := Option.some.inj eq
  cases correct <;> cases e
end Reply
