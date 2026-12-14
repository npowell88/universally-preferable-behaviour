import Book
import Audit
set_option autoImplicit false
namespace Book.Tests
open Direct Direct.Universal Direct.Audit

-- Permission to change possession without a claim to retain. Applies to
-- every outsider, hence includes both stealing and recovery. No title change.
def access (x : Lighter) (p : Person) := p ≠ x.holder

theorem open_lighter : (∀ x p, Steals x p p → access x p) ∧
    access start .doug ∧ access held .bob ∧ ¬ Simultaneous start ∧
    ¬ (access start .doug → ¬ access held .bob) :=
  ⟨(fun _ _ h => h.2.1),(fun h => nomatch h),(fun e => recovery.2.1 e.symm),not_simultaneous _,
    fun h => no_protected_access (may := access) (fun _ _ n => n) h⟩

-- The exact price on the disputed cases, NOT for all interventions.
theorem cost {J : Standard arena} {s : Scene} {p i : Prop} (bad : ¬ p) (imposed : i) :
    Classification (J s) p i ↔ Duty J s := by
  refine ⟨fun c => verdict c bad imposed,?_⟩
  intro d
  exact ⟨.evil,⟨d.1,fun h => Bool.false_ne_true (d.2 true h).symm⟩,
    (fun h => nomatch h),fun h => False.elim h⟩

-- Remove only the middle filter. The existing uniform exception passes
-- the positive test and actually grants the completed contested taking.
def WithoutMiddle (P : Bool → Prop) (possible : Prop) :=
  ∃ g, Fits P g ∧ (g = .good → possible)

def imposed (s : Scene) := s.f.act.context = .initiated ∧ ¬ Valid (s.f.w .recipient)

theorem bike_rival : Live loose ∧ Uniform loose ∧ imposed (scene bike) ∧
    WithoutMiddle (loose (scene bike)) (Feasible theft) ∧
    loose (scene bike) true ∧ loose (scene bike) false ∧
    ¬ Classification (loose (scene bike)) (Feasible theft) (imposed (scene bike)) := by
  have i : imposed (scene bike) := ⟨rfl,bike.actual.1 rfl⟩
  have take := rival.2.2.2.1
  have stop := rival.2.2.2.2.1
  refine ⟨rival.1,rival.2.1,i,⟨.neutral,⟨take,stop⟩,fun h => nomatch h⟩,take,stop,?_⟩
  intro c
  have d := verdict (J := loose) (s := scene bike) c (pair_fails (.inl rfl)) i
  exact Bool.false_ne_true (d.2 true take).symm

-- Remove only the feasibility requirement: an imposition can be mandatory.
theorem no_positive_test : ∃ g, Fits (fun b => b = true) g ∧
    (Middle g → ¬ True) ∧ ¬ Feasible murder ∧ ¬ (g = .good → Feasible murder) := by
  have n : ¬ Feasible murder := pair_fails (.inr rfl)
  exact ⟨.good,⟨rfl,Bool.false_ne_true⟩,(fun h => False.elim h),n,fun h => n (h rfl)⟩

-- A single witness on the original domain. The broad reading of imposition
-- is a choice, not a deduction from the lighter or the island.
theorem broad (s : Scene) (t : targeted s.f.act) : imposed s := by
  obtain ⟨init,n⟩ := blocked _ t
  refine ⟨init,?_⟩
  intro valid
  obtain ⟨w,r,_,v⟩ := (joint_iff s.f).mpr valid
  exact n ⟨w,r,v⟩

theorem witness : (∀ s : Scene, targeted s.f.act → imposed s ∧
    ∀ possible, Classification (standard s) possible (imposed s)) ∧
    (∀ f, f = agreement ∨ f = defense →
      Classification (standard (scene f)) False (imposed (scene f)) ∧
      standard (scene f) true ∧ standard (scene f) false) := by
  constructor
  · intro s t
    have i := broad s t
    refine ⟨i,fun _ => ⟨.evil,⟨refrain _,?_⟩,(fun h => nomatch h),fun h => False.elim h⟩⟩
    exact fun h => i.2 ((joint_iff _).mp (h rfl i.1))
  · intro f h
    have pair : standard (scene f) true ∧ ¬ imposed (scene f) := by
      rcases h with rfl|rfl
      · exact ⟨controls.2.1,fun i => i.2 ⟨rfl,rfl,rfl,rfl⟩⟩
      · exact ⟨controls.2.2.2.1,fun i => nomatch i.1⟩
    exact ⟨⟨.neutral,⟨pair.1,refrain f⟩,(fun e => nomatch e),fun _ => pair.2⟩,pair.1,refrain f⟩

end Book.Tests
