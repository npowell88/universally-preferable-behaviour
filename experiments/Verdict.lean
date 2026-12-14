import Refusal
set_option autoImplicit false
namespace Verdict
open Pursuit Liberty Universal
-- Fix the reasons, not just the formal shape of the UPB test.
theorem fixed {g : Arena} {B : Reason g} {R S : Rule g} (yes : UPB B R)
    (no : UPB B S) (s : g.Case) (a : g.Question) (y : R s a true) (n : S s a false) : False :=
  (answers (local_cost no)).2 s a n ((answers (local_cost yes)).1 s a y)

theorem separating (w : Wish) (i : Bool) (want : w i = true) :
    ¬ ∃ B, UPB B (code (test .wish w)) ∧ UPB B (code (test .closed w)) := by
  rintro ⟨B,y,n⟩
  exact fixed y n false (Move.install i) want rfl

-- The earlier rule-level test in the SAME switch setting. No bridge to
-- universal willingness is assumed. Check successful exercises and refusal.
theorem original : Full (Burden.Switch.filter false) ∧
    Necessity.Fits scene (Burden.Switch.may false) ∧
    ¬ Necessity.Covers scene (Burden.Switch.may false) ∧
    Burden.Switch.may false rest ∧ Burden.Switch.may false resist ∧
    ¬ Burden.Switch.may false Burden.Switch.fake ∧
    (∀ i, Criteria.Optional (Burden.Switch.may false) (solo i) ∧
      Benefit.Imposes (Burden.Switch.effect i) ∧ ¬ Necessity.Joint scene (solo i)) := by
  obtain ⟨f,_,a,b,c,_⟩ := Burden.Switch.policies false
  have h := (Liberty.rival false).2.2.2.2.2
  refine ⟨f,h.1,h.2,a,b,c,?_⟩
  intro i
  exact ⟨(Liberty.rival false).2.2.1 i,(Burden.Switch.intervention i).2.1,(realized i).2⟩

-- On the original switch, reinterpret the OTHER press solely as an available
-- counter-move after opposition. No behavioral or moral identification of
-- all defensive acts with pressing the opposite switch is intended.
def play (i g p : Bool) : Play := if i then ⟨g,p,true,true⟩ else ⟨p,g,true,true⟩
def access (guarded : Bool) : Refusal.Policy := fun i a g p =>
  Refusal.feasible a g ∧ Burden.Switch.may guarded (play i g p)

theorem actual (i g p : Bool) : wins (play i g p) i = true ↔ Refusal.imposed g p := by
  unfold Refusal.imposed
  cases i <;> cases g <;> cases p <;> decide

theorem hardTest : (∀ i, Refusal.canStayOut (access false) i true ∧
    ¬ Refusal.canStayOut (access false) i false ∧ access false i true false true) ∧
    Refusal.transport (access false) ∧ ¬ Refusal.safe (access false) ∧
    Refusal.safe (access true) := by
  have permit : ∀ i, access false i false false true := by
    intro i; cases i <;> exact ⟨fun e => e,rfl⟩
  refine ⟨?_,fun i _ => permit i,?_,?_⟩
  · intro i
    refine ⟨⟨true,fun _ => rfl,⟨fun _ => rfl,?_⟩,fun _ _ h => Bool.false_ne_true h.2.symm⟩,
      fun h => ((Refusal.unable _ _).mp h).2 (permit i),⟨fun _ => rfl,?_⟩⟩ <;> cases i <;> rfl
  · exact fun h => h false false false true (fun e => e) (permit false) ⟨rfl,rfl⟩
  · rintro i _ _ _ _ ⟨_,h⟩ ⟨rfl,rfl⟩
    cases i <;> cases h
end Verdict
