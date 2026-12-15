import Direct
import Burden
set_option autoImplicit false
namespace Burden.Compare
open Direct Direct.Universal
abbrev Test := Scene → Prop
def initiated (s : Scene) := s.f.act.context = .initiated
def burden (I G : Test) (J : Standard arena) :=
  requiresCase (fun s => initiated s ∧ I s) (fun s => J s true) G

def missing (s : Scene) := ¬ Valid (s.f.w .recipient)

theorem exact_price (I G : Test) (J : Standard arena)
    (sound : ∀ s, initiated s → I s → missing s)
    (scope : ∀ s, initiated s → missing s → I s)
    (absent : ∀ s, initiated s → missing s → ¬ G s) :
    burden I G J ↔ Covers J := by
  constructor
  · intro h s i ok
    apply (joint_iff _).mpr
    have d : Valid (s.f.w .recipient) ∨ missing s := by
      unfold missing Valid; exact Decidable.em _
    exact d.resolve_right (fun n => absent s i n (h s ⟨i,scope s i n⟩ ok))
  · exact fun old s h ok => (sound s h.1 h.2 ((joint_iff _).mp (old s h.1 ok))).elim

-- Use only the five case facts, without assuming global coverage.
theorem sufficient {I G : Test} {J : Standard arena} (liveJ : Live J)
    (rule : burden I G J) (casesIn : ∀ s : Scene, targeted s.f.act → I s ∧ ¬ G s) :
    AllFive (fun a => ∀ s : Scene, s.f.act = a → Duty J s) := by
  apply cases_of_target
  rintro _ t s rfl
  obtain ⟨i,n⟩ := casesIn s t
  exact only_refrain liveJ s (fun ok => n (rule s ⟨(blocked _ t).1,i⟩ ok))

-- Filling in a justification test after seeing the policy is vacuous.
theorem manufactured (I : Test) (J : Standard arena) : ∃ G, burden I G J :=
  ⟨fun s => J s true,fun _ _ ok => ok⟩

-- Even absence of assent is broader than an express refusal; still weaker than the authorization test.
def noYes (s : Scene) := (s.f.w .recipient).assent = false
def assentOnly : Standard arena := fun s p => p = true → initiated s →
  (s.f.w .recipient).assent = true

def item (x : Bool) : Scene :=
  ⟨⟨theft,offer ⟨x,true,false,true⟩,
    ⟨fun _ h => Bool.false_ne_true h.2.2.1,fun h => by cases h.1⟩,false,false⟩,
    ⟨.alice,.bob,by intro e; cases e⟩,false,true,false⟩

theorem narrower :
    Live assentOnly ∧ burden noYes (fun _ => False) assentOnly ∧
    ¬ assentOnly (item false) true ∧ assentOnly (item true) true ∧
    (item true).f.act = theft ∧ ¬ Covers assentOnly := by
  exact ⟨fun _ => ⟨false,fun e => (Bool.false_ne_true e).elim⟩,
    fun _ h ok => Bool.false_ne_true (h.2.symm.trans (ok rfl h.1)),
    fun h => Bool.false_ne_true (h rfl rfl),fun _ _ => rfl,rfl,
    fun h => Bool.false_ne_true ((joint_iff _).mp (h (item true) rfl (fun _ _ => rfl))).2.2.1⟩
end Burden.Compare
