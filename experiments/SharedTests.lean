import Switch
set_option autoImplicit false
namespace SharedTests
open Burden
variable {A K I : Type}
-- These are non-negotiable constraints, not just considerations.
def binding (C : K → A → Prop) (T : I → A → Prop) :=
  ∀ k a, C k a → safe T a

theorem veto {C : K → A → Prop} {T : I → A → Prop} (h : binding C T)
    {x y : A} (d : dominates T x y) : ∀ k, ¬ C k y := by
  obtain ⟨_,i,_,n⟩ := d
  exact fun k ok => n (h k y ok i)

-- The richest class of common constraints includes arbitrarily tailored ones.
-- The reverse construction shows the cost, not an independent foundation.
theorem exact (C : K → A → Prop) (x y : A) (different : x ≠ y) :
    (∃ T : Unit → A → Prop, binding C T ∧ dominates T x y) ↔ ∀ k, ¬ C k y := by
  constructor
  · rintro ⟨_,h,d⟩; exact veto h d
  · intro n
    exact ⟨fun _ a => a ≠ y,fun k _ ok _ e => n k (e ▸ ok),
      (fun _ _ => different),(),different,fun h => h rfl⟩

-- At a unanimously admitted comparator this needs no additional premises.
theorem split (C : K → A → Prop) (x y : A) (h : safe C x) :
    dominates C x y ↔ ∃ k, ¬ C k y := by
  constructor
  · rintro ⟨_,k,_,n⟩; exact ⟨k,n⟩
  · exact less_risk C x y h

-- A second notion of common ground: a reason *every code* regards as decisive.
def strictForEach (C : K → A → Prop) (B : K → A → A → Prop) :=
  ∀ k a, C k a → ∀ b, ¬ B k b a

theorem decisive {C : K → A → Prop} {B : K → A → A → Prop}
    (h : strictForEach C B) {x y : A} (d : ∀ k, B k x y) : ∀ k, ¬ C k y :=
  fun k ok => h k y ok x (d k)

-- The original correction procedure, both structural policies and the
-- same opposed, accurately recorded outcome, in one model.
open Liberty Challenge Burden.Switch
theorem switch_gap (r : Bool) :
    (Recheck (common v) ∧ Coherent (common v) ∧ Weight (common v) ∧ Shared (common v)) ∧
    (∀ i, Full (Burden.Switch.filter i) ∧ extendsEvidence v (v i)) ∧
    Benefit.Imposes (effect r) ∧ responsible v (solo r) (fun _ => none) ∧
    may false (solo r) ∧ dominates may rest (solo r) ∧
    (∀ (T : I → Play → Prop), binding may T → ∀ p, ¬ dominates T p (solo r)) ∧
    ¬ (∀ y, may false y → ∀ x, ¬ dominates may x y) := by
  have ok := (contest r).1
  have d := (safer r).2.1
  exact ⟨joint_countermodel.1,joint_countermodel.2.1,(intervention r).2.1,silent _ _,ok,d,
    fun _ h _ e => veto h e false ok,fun h => h _ ok _ d⟩

-- A real common constraint can still eliminate the false record.
def accuracy (_ : Unit) (p : Play) := p.honest = true
theorem accuracy_control (r : Bool) : binding may accuracy ∧ dominates accuracy rest fake ∧
    ¬ dominates accuracy rest (solo r) ∧ ¬ dominates accuracy (solo r) rest := by
  have h : binding may accuracy := fun i p ok _ => (both (Burden.Switch.filter i) p).mp ok false
  exact ⟨h,less_risk _ _ _ (h false rest (policies false).2.2.1) ⟨(),Bool.false_ne_true⟩,
    fun d => veto h d false (contest r).1,fun d => veto h d false (policies false).2.2.1⟩

-- Any action can be disqualified by adding a code, even one with a
-- symmetric, live, fully reported pair of tests. No covert third verdict.
inductive OptionA where | rest | gift | trade | defend | fabricate

def screen (strict : Bool) (a : OptionA) : Bool → Bool
  | false => match a with | .fabricate => false | _ => true
  | true => match a with | .rest => true | _ => !strict
abbrev votes (i : Bool) (a : OptionA) := admissible (screen i) a

theorem restrictive (a : OptionA) (which : a = .gift ∨ a = .trade ∨ a = .defend) :
    (∀ i, Full (screen i) ∧ votes i .rest ∧ ¬ votes i .fabricate) ∧
    votes false a ∧ ¬ votes true a ∧ dominates votes .rest a ∧
    ¬ dominates (fun _ : Unit => votes false) .rest a := by
  have restOK : safe votes .rest := by intro i; cases i <;> rfl
  have pair : votes false a ∧ ¬ votes true a := by
    rcases which with h|h|h <;> subst a <;> exact ⟨rfl,Bool.false_ne_true⟩
  exact ⟨fun i => ⟨all_four _ _ (restOK i),restOK i,by cases i <;> exact Bool.false_ne_true⟩,
    pair.1,pair.2,less_risk votes _ _ restOK ⟨true,pair.2⟩,
    fun ⟨_,_,_,n⟩ => n pair.1⟩
end SharedTests
