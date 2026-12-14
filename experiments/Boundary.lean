import Alternatives
import Ideas
set_option autoImplicit false
namespace Boundary
open Alternatives Burden Direct Direct.Universal
variable {I : Type}
-- Pass marks a feature only; it is NOT required of each permitted plan.
abbrev Goals (K : Type) := Facts → K → Bool → Prop
def ranking (F : Goals I) : Reason arena := fun x y =>
  dominates (tests (Pass x.1) (F x.1)) x.2 y.2
-- Only the proposed bar on avoidable failures, not all of Grounded.
def sparing (F : Goals I) (J : Standard arena) :=
  ∀ s : Scene, J s true → ¬ Pass s.f true → ¬ ranking F (s.f,false) (s.f,true)

def matchStop (F : Goals I) (f : Facts) := matchesAll (F f) false true

theorem avoidable (F : Goals I) (f : Facts) (n : ¬ Pass f true) :
    ranking F (f,false) (f,true) ↔ matchStop F f :=
  comparison _ _ (refrain f) n

theorem price (F : Goals I) (J : Standard arena) : sparing F J ↔
    ∀ s : Scene, J s true → matchStop F s.f → Pass s.f true := by
  constructor
  · intro h s ok m
    have d : Pass s.f true ∨ ¬ Pass s.f true := complete s true
    exact d.resolve_right (fun n => h s ok n ((avoidable F s.f n).mpr m))
  · exact fun h s ok n d => n (h s ok ((avoidable F s.f n).mp d))

theorem old (F : Goals I) {J : Standard arena} (c : Covers J) : sparing F J :=
  fun s ok n => (n (fun _ i => c s i ok)).elim

theorem collapse (F : Goals I) (J : Standard arena)
    (all : ∀ f, ¬ Pass f true → matchStop F f) : sparing F J ↔ Covers J := by
  refine ⟨?_,old F⟩
  intro h s i ok
  have d : Pass s.f true ∨ ¬ Pass s.f true := complete s true
  exact (d.resolve_right (fun n => n ((price _ _).mp h s ok (all _ n)))) rfl i

theorem blockedPlan (f : Facts) (t : targeted f.act) : ¬ Pass f true := by
  intro h
  obtain ⟨i,n⟩ := blocked _ t
  obtain ⟨w,r,_,v⟩ := h rfl i
  exact n ⟨w,r,v⟩

theorem five (F : Goals I) {J : Standard arena} (l : Live J) (h : sparing F J)
    (localMatch : ∀ f : Facts, targeted f.act → matchStop F f) :
    AllFive (fun a => ∀ s : Scene, s.f.act = a → Duty J s) := by
  apply cases_of_target
  rintro _ t s rfl
  exact only_refrain l s (fun ok => blockedPlan _ t ((price _ _).mp h s ok (localMatch _ t)))

-- On this two-plan domain, the hypothesized fit on the five is also
-- necessary for those exclusions under the very same grounded ranking.
theorem reverse (F : Goals I) {J : Standard arena} (g : Grounded (ranking F) J) :
    (∀ s : Scene, targeted s.f.act → ¬ J s true) ↔
    (∀ f : Facts, targeted f.act → matchStop F f) := by
  constructor
  · intro h f t
    exact (avoidable _ _ (blockedPlan f t)).mp ((Ideas.local_test g (Audit.scene f)).mp (h _ t))
  · intro h s t
    exact (Ideas.local_test g s).mpr ((avoidable _ _ (blockedPlan s.f t)).mpr (h _ t))

-- A factual rival: count actually exercising a resource-saving taking.
-- Not a defense of savings as an ethically relevant end.
def saving (f : Facts) (_ : Unit) (b : Bool) := b = true ∧ Audit.rider f

theorem weaker : sparing saving Audit.loose ∧ ¬ Covers Audit.loose ∧
    Audit.loose (Audit.scene Audit.bike) true ∧ ¬ matchStop saving Audit.bike ∧
    ¬ Audit.loose (Audit.scene Audit.child) true := by
  refine ⟨(price _ _).mpr ?_,Audit.rival.2.2.2.2.2.2.1,Audit.rival.2.2.2.1,?_,
     Audit.rival.2.2.2.2.2.1⟩
  · rintro s (h|h) m
    · exact h
    · exact (Bool.false_ne_true (m () ⟨rfl,h⟩).1).elim
  · exact fun m => Bool.false_ne_true (m () ⟨rfl,rfl,rfl⟩).1

-- This goal would make a resource-saving authorized transaction compulsory
-- under full stability. It cannot simply be included without side effects.
theorem voluntary_cost :
    ¬ ranking saving (Audit.bike,false) (Audit.bike,true) ∧
    ¬ ranking saving (Audit.bike,true) (Audit.bike,false) ∧
    ranking saving (Audit.agreement,true) (Audit.agreement,false) ∧
    ¬ Grounded (ranking saving) Audit.loose := by
  have d : ranking saving (Audit.agreement,true) (Audit.agreement,false) := by
    apply less_risk
    · intro i; cases i with
      | none => exact Audit.controls.2.1
      | some => exact ⟨rfl,rfl,rfl⟩
    · exact ⟨some (),fun h => Bool.false_ne_true h.1⟩
  have n : ¬ Pass Audit.bike true := blockedPlan _ (.inr (.inr (.inr (.inr rfl))))
  exact ⟨fun h => weaker.2.2.2.1 ((avoidable _ _ n).mp h),fun h => n (h.1 none (refrain _)),
    d,fun g => g.1 (Audit.scene Audit.agreement) false (.inl (refrain _)) true d⟩

-- Count the same saving as a counterconsideration only on a failed test.
-- This is a deliberately tailored stress test, not an independent norm.
def exceptionGoal (f : Facts) (i : Unit) (b : Bool) := saving f i b ∧ ¬ Pass f true

theorem fitted : Grounded (ranking exceptionGoal) Audit.loose := by
  constructor
  · intro s p ok q d
    change Bool at p q
    cases p <;> cases q
    · obtain ⟨_,_,y,n⟩ := d; exact n y
    · obtain ⟨inc,i,yes,no⟩ := d
      cases i with
      | none => exact no (refrain _)
      | some => exact yes.2 (inc none (refrain _))
    · rcases ok with h|h
      · obtain ⟨_,i,yes,no⟩ := d
        cases i with
        | none => exact no h
        | some => exact Bool.false_ne_true yes.1.1
      · have m := (avoidable exceptionGoal s.f)
        have dec : Pass s.f true ∨ ¬ Pass s.f true := complete s true
        rcases dec with t|n
        · obtain ⟨_,i,yes,no⟩ := d
          cases i with
          | none => exact no t
          | some => exact Bool.false_ne_true yes.1.1
        · exact Bool.false_ne_true ((m n).mp d () ⟨⟨rfl,h⟩,n⟩).1.1
    · obtain ⟨_,_,y,n⟩ := d; exact n y
  · intro s p bad
    change Bool at p
    cases p with
    | false => exact (bad (.inl (refrain _))).elim
    | true =>
      have n : ¬ Pass s.f true := fun h => bad (.inl h)
      exact ⟨false,.inl (refrain _),.one ((avoidable exceptionGoal s.f n).mpr
        (fun _ h => (bad (.inr h.1.2)).elim))⟩

theorem fitted_report : UPB (ranking exceptionGoal) (report Audit.loose) ∧
    ¬ Covers Audit.loose ∧ Audit.loose (Audit.scene Audit.bike) true ∧
    Audit.loose (Audit.scene Audit.bike) false ∧
    (∀ b, Audit.loose (Audit.scene Audit.agreement) b) ∧
    (∀ b, Audit.loose (Audit.scene Audit.defense) b) ∧
    ¬ Audit.loose (Audit.scene Audit.child) true := by
  refine ⟨reports Audit.rival.1 Audit.rival.2.1 fitted,weaker.2.1,weaker.2.2.1,
    .inl (refrain _),?_,?_,weaker.2.2.2.2⟩
  · intro b; cases b
    · exact .inl (refrain _)
    · exact .inl Audit.controls.2.1
  · intro b; cases b
    · exact .inl (refrain _)
    · exact .inl Audit.controls.2.2.2.1
end Boundary
