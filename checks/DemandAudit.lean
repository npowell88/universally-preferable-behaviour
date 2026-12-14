import Demand
import EnforcementAudit
set_option autoImplicit false
namespace Demand.Tests
open Direct.Universal Enforcement Enforcement.Tests Enforcement.Tests.Act

-- General application. Do not assume a Warrant, a ranking by consent,
-- or a duty to defend. The two Scope premises concern the chosen conduct.
theorem bicycle {b : Reason dispute} {r : Rule dispute} {j : Standard dispute}
    {e : Demands dispute} (i : Bool) (lv : Live j) (un : Uniform j)
    (gr : Grounded b j) (h : Honors j r) (total : Complete r)
    (free : r (i,keep) true true) (possible : Admissible j e) (fixed : NotOptional j e)
    (scope : ∀ a, a = attempt ∨ a = take → Scope r e (link i a keep)) :
    Enforcement.Tests.duty r i attempt ∧ Enforcement.Tests.duty r i take :=
  no_override i ⟨j,lv,un,gr,h⟩ total free
    (fun a t => warrant lv un gr possible fixed (scope a t))

-- Not an empty class: a specific demand against falsifying assent is valid.
-- It is consistent with the rival code and does not settle the bicycle.
def honest : Demands dispute := fun s a => s.2 = falseRecord ∧ a = true

theorem gap (i : Bool) :
    UPB (rank .reciprocal) (code .reciprocal) ∧ Complete (code .reciprocal) ∧
    Admissible (policy .reciprocal) honest ∧ NotOptional (policy .reciprocal) honest ∧
    honest (i,falseRecord) true ∧ optional .reciprocal i keep ∧ optional .reciprocal i take ∧
    ¬ Scope (code .reciprocal) honest (link i take keep) ∧
    ¬ Warrant (rank .reciprocal) (code .reciprocal) (link i take keep) := by
  have old := reciprocal_case i
  refine ⟨(passes _).1,(passes _).2,?_,?_,⟨rfl,rfl⟩,old.1,old.2.2.1,?_,old.2.2.2.2.2.2.1⟩
  · rintro _ _ ⟨_,rfl⟩
    exact ⟨false,.inl rfl,Bool.false_ne_true⟩
  · rintro s _ ⟨e,rfl⟩ opt
    have h := (may_iff .reciprocal s true).mp opt.2
    rw [e] at h
    rcases h with h|h <;> cases h
  · intro c
    cases (show keep = falseRecord from (c old.2.2.1.1).1)

-- Call exactly this demand enforceable. Test each filter separately.
def stop (a : Act) (q : Bool) : Demands dispute := fun s b => s.2 = a ∧ b = q

theorem optional_gap (i : Bool) :
    Scope (code .reciprocal) (stop keep true) (link i take keep) ∧
    Admissible (policy .reciprocal) (stop keep true) ∧
    ¬ NotOptional (policy .reciprocal) (stop keep true) ∧
    ¬ Reasons (rank .reciprocal) (i,keep) true := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,?_,?_,?_⟩
  · rintro _ _ ⟨_,rfl⟩
    exact ⟨false,.inl rfl,Bool.false_ne_true⟩
  · exact fun n => n (i,keep) true ⟨rfl,rfl⟩
      ⟨⟨false,.inl rfl,Bool.false_ne_true⟩,true,.inr rfl,rfl⟩
  · intro d
    obtain ⟨_,h⟩ := d true rfl
    exact h.2 (.inr rfl)

-- 'Do not refrain from falsifying assent' has no admissible compliance.
-- Merely excluding optional compliance would let this through.
theorem impossible_gap (i : Bool) :
    NotOptional (policy .reciprocal) (stop falseRecord false) ∧
    ¬ Admissible (policy .reciprocal) (stop falseRecord false) ∧
    ¬ Supported (rank .reciprocal) (i,falseRecord) false false := by
  have bad (s : Case) (e : s.2 = falseRecord) :
      ¬ CanComply (policy .reciprocal) s false := by
    rintro ⟨p,h,no⟩
    change ok .reciprocal s.2 p at h
    rw [e] at h
    exact h.elim no Bool.false_ne_true
  refine ⟨?_,fun h => bad (i,falseRecord) rfl (h _ _ ⟨rfl,rfl⟩),?_⟩
  · rintro s _ ⟨e,rfl⟩ opt
    exact bad s e opt.1
  · exact fun n => consistent (public_answer (passes .reciprocal).1
      (s := (i,falseRecord)) (a := false) (v := true) (.inl rfl)) n

-- Defense: read the independent comparison first, without a verdict on
-- guarding. A separate grant of optional defense actually triggers Scope.
theorem defense (i : Bool) :
    Reasons (rank .protectedUse) (i,attempt) true ∧
    UPB (rank .protectedUse) (onlyBan (i,attempt) true) ∧
    optional .protectedUse i Act.guard ∧ optional .protectedUse i transfer ∧
    Warrant (rank .protectedUse) (code .protectedUse) (link i Act.guard attempt) := by
  have d : Reasons (rank .protectedUse) (i,attempt) true := by
    intro p act
    have eq : p = true := act
    subst p
    refine ⟨false,.inl rfl,?_⟩
    rintro (h|h) <;> cases h
  have u := (passes .protectedUse).1
  have old := protected_case i
  exact ⟨d,separate u d,old.2.2.1,old.2.2.2.1,fun _ => (criterion u _ _).mpr d⟩

-- Change the permission to guard while holding the alleged duty to stop
-- withholding fixed. Neither code supports that duty.
theorem switch (i : Bool) :
    code .reciprocal (i,Act.guard) true true ∧ code .noResistance (i,Act.guard) true false ∧
    (∀ p q, Step (rank .reciprocal) (i,keep) q p ↔ Step (rank .noResistance) (i,keep) q p) ∧
    ¬ Supported (rank .reciprocal) (i,keep) true false ∧
    ¬ Supported (rank .noResistance) (i,keep) true false := by
  refine ⟨.inr rfl,(distinct i).1,fun _ _ => Iff.rfl,?_,?_⟩
  · exact fun n => (optional_gap i).2.2.2 (extract n)
  · exact fun n => consistent (public_answer (passes .noResistance).1 (distinct i).2.1) n
-- Use precisely the standard witnessing each passing report. In both
-- examples the comparison, demand class and permissions are simultaneous.
def fits (m : Mode) (e : Demands dispute) :=
  ∃ j, Live j ∧ Uniform j ∧ Grounded (rank m) j ∧ Honors j (code m) ∧
    Admissible j e ∧ NotOptional j e

theorem paired (i : Bool) :
    (fits .reciprocal honest ∧ optional .reciprocal i take ∧
      ¬ Warrant (rank .reciprocal) (code .reciprocal) (link i take keep)) ∧
    (fits .protectedUse (stop attempt true) ∧ optional .protectedUse i Act.guard ∧
      Scope (code .protectedUse) (stop attempt true) (link i Act.guard attempt) ∧
      (∀ a, a = attempt ∨ a = take →
        Scope (code .protectedUse) (stop attempt true) (link i a keep))) := by
  have fit (m : Mode) (e : Demands dispute)
      (bans : ∀ s a, e s a → code m s a false) : fits m e := by
    have u := (passes m).1
    obtain ⟨j,lv,un,gr,h⟩ := u
    exact ⟨j,lv,un,gr,h,(price lv un gr e).mpr
      (fun s a x => public_answer (passes m).1 (bans s a x))⟩
  have rival := reciprocal_case i
  refine ⟨⟨fit _ _ ?_,rival.2.2.1,rival.2.2.2.2.2.2.1⟩,
    fit _ _ ?_,(defense i).2.2.1,fun _ => ⟨rfl,rfl⟩,?_⟩
  · rintro ⟨k,a⟩ _ ⟨eq,rfl⟩
    change a = falseRecord at eq
    subst a
    exact (reciprocal_case k).2.2.2.2.2.1
  · rintro ⟨k,a⟩ _ ⟨eq,rfl⟩
    change a = attempt at eq
    subst a
    exact (protected_case k).2.2.2.2.1.1
  · intro a t
    rcases t with rfl|rfl <;> rintro (h|h) <;> cases h
end Demand.Tests
