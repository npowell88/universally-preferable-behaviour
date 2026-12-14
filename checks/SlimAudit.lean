import Prohibitions
set_option autoImplicit false
namespace Slim.Checks

def yes : Decision := ⟨true,true,true,true⟩
theorem validYes : Valid yes := ⟨rfl,rfl,rfl,rfl⟩

theorem cost {X : Type} (F : X → Facts) (P : X → Bool → Prop) :
    Covers F P ↔ ∀ x, (F x).initiated = true → P x true → Valid (F x).recipient := by
  constructor
  · intro h x i g
    obtain ⟨_,_,v⟩ := h x i g
    exact v
  · exact fun h x i g => ⟨yes,validYes,h x i g⟩

-- Exactly one component fails in each test; apparent assent remains possible.
def failed : Kind → Decision
  | .adultChildContact => { yes with capable := false }
  | .intrusion .forcedLabor | .intrusion .coercion => { yes with free := false }
  | .intrusion .deceptiveTaking => { yes with informed := false }
  | _ => { yes with assent := false }

def sample (k : Kind) : Facts := ⟨k,true,failed k⟩
theorem realized (k : Kind) : Evidence k (failed k) := by
  cases k with
  | intrusion j =>
    cases j
    all_goals first | rfl | exact fun h => Bool.false_ne_true h.1
  | premeditatedKilling | sexualContact => exact fun h => Bool.false_ne_true h.1
  | _ => rfl

def test (s : Facts) (b : Bool) := b = true → s.initiated = true → Valid s.recipient
theorem live : Live test := fun _ => ⟨false,fun e => by cases e⟩
theorem covers : Covers id test := (cost id test).mpr (fun _ i g => g rfl i)
theorem everyKind (k : Kind) : Duty test (sample k) :=
  prohibitions live covers _ rfl (realized k)

-- Scope checks: no unconditional ban from the label; non-initiation matters.
theorem controls (k : Kind) :
    (∀ b, test ⟨k,true,yes⟩ b) ∧ (∀ b, test ⟨k,false,failed k⟩ b) := by
  exact ⟨fun _ _ _ => validYes, fun _ _ i => False.elim (Bool.false_ne_true i)⟩

-- No extrapolation from a ban on interference to a positive liberty.
theorem strict : Live (fun _ : Facts => fun b => b = false) ∧
    Covers id (fun _ => fun b => b = false) ∧
    ¬ ((fun _ : Facts => fun b => b = false) ⟨.intrusion .take,true,yes⟩ true) := by
  exact ⟨fun _ => ⟨false,rfl⟩,(fun _ _ h => by cases h),fun e => by cases e⟩

theorem dropLive : Covers id (fun _ _ => False) ∧
    ¬ Duty (fun _ _ => False) (sample (.intrusion .attack)) :=
  ⟨fun _ _ h => False.elim h,fun h => h.1⟩

theorem dropCover : Live (fun _ : Facts => fun _ => True) ∧
    ¬ Duty (fun _ _ => True) (sample (.intrusion .take)) :=
  ⟨fun _ => ⟨false,trivial⟩,fun h => Bool.false_ne_true (h.2 true trivial).symm⟩

end Slim.Checks
