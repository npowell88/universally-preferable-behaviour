import Trial
set_option autoImplicit false
namespace Preference
open Universal RuleTest
variable {g : Arena} {I : Type} {F : Practical.Tests g I} {B : Reason g}

def Omits (g : Arena) (m t : g.Question) (s : g.Case) (p : g.Plan s) :=
  ¬ g.occurs s m p ∧ ¬ g.occurs s t p

-- The comparison is STRICT and holds against EVERY violation.
-- It need not rank every plan that omits the acts above every violation.
def PreferAbstaining (B : Reason g) (m t : g.Question) :=
  ∀ s p, (g.occurs s m p ∨ g.occurs s t p) →
    ∃ q, Omits g m t s q ∧ Step B s q p

-- A direct route from strict comparative preference.
-- No consent, property theory, or willing test appears in this argument.
theorem from_preference {R : Rule g} (one : UPB B R) {m t : g.Question}
    (pref : PreferAbstaining B m t) : UPB B (abstain g m t) := by
  obtain ⟨j,live,u,obj,_⟩ := one
  refine ⟨j,live,u,obj,?_,?_⟩
  · rintro _ _ ⟨_,bad⟩
    cases bad
  · rintro s a ⟨which,_⟩ ⟨p,good,occ⟩
    have act : g.occurs s m p ∨ g.occurs s t p := by
      rcases which with eq | eq
      · exact .inl (eq ▸ occ)
      · exact .inr (eq ▸ occ)
    obtain ⟨q,_,step⟩ := pref s p act
    exact obj.1 s p good q step

-- Reverse audit, using the old strict-inclusion comparison. No P4.
theorem price (e : Practical.Exchange F) (l : Live (Practical.Joint F)) (m t : g.Question) :
    UPB (Practical.Better F) (abstain g m t) ↔ PreferAbstaining (Practical.Better F) m t := by
  constructor
  · intro ok s p act
    have avoid := (consequence m t ok s).2
    have bad : ¬ Practical.Joint F s p := by
      intro good
      have pair := avoid p (Practical.safe good)
      exact act.elim pair.1 pair.2
    obtain ⟨q,good⟩ := l s
    exact ⟨q,avoid q (Practical.safe good),Practical.best good bad⟩
  · intro pref
    have one : UPB (Practical.Better F) (fun _ _ _ => False : Rule g) := by
      have empty : Honors (Practical.Joint F) (fun _ _ _ => False : Rule g) :=
        ⟨fun _ _ h => False.elim h,fun _ _ h => False.elim h⟩
      exact individual (Practical.standard e l (V := Honors (Practical.Joint F)) (fun _ h => h)) empty
    exact from_preference one pref

-- Non-vacuous content of the rival. Common compliance really does
-- require something (accurate reporting), and every such duty has the
-- earlier ideal-willing property, not just the singleton test.
open Trial Trial.Act

theorem shared_content : Criteria.Duty (valid false) (fun a => accurate a = true) ∧
    (∀ D : Act → Prop, Criteria.Duty (valid false) D →
      ∃ a w, valid false a ∧ frame.realizes a w ∧ D a ∧
        ∀ r, ∃ b, D b ∧ frame.wills b w r) ∧
    ¬ PreferAbstaining cmp murder theft ∧
    PreferAbstaining (Practical.Better (checks true)) murder theft := by
  have mot := motivated false
  have iff := fun d => price (Practical.from_matched matched (checks d)) (possible d) murder theft
  exact ⟨⟨⟨refrain,rfl⟩,fun _ h => h⟩,
    fun _ h => Necessity.necessary_content mot.1 mot.2.1 h.2,
    fun x => optional_at_rule_level.2.2.2 ((iff false).mpr x),
    (iff true).mp positive.2.2.2.2.2.2⟩

-- The finite profile is not a counterexample to universal abstention
-- as a POSSIBLE way of life. The same witness works pointwise at
-- arbitrary times and for either assignment of the two people.
theorem repeated {Time : Type} (who : Time → world.Case) :
    ∃ plan : Time → Act, ∀ t, rule false (who t) (plan t) true ∧
      Necessity.Joint frame (plan t) ∧ avoids (plan t) := by
  refine ⟨fun _ => refrain,fun _ => ⟨rfl,profile.2.2.1,?_,?_⟩⟩
  · exact fun m => Act.noConfusion m
  · exact fun t => Act.noConfusion t
end Preference
