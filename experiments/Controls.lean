import Comparison
set_option autoImplicit false
namespace Wish
open Direct Direct.Universal

-- No extra assumption about the label 'theft'. Both answers use the SAME
-- open description, resources unchanged, with no resistance variable.
def response (a : Bool) : Scene :=
  Audit.scene ⟨Audit.agreement.act,offer {yes with assent := a},
    ⟨(fun h => nomatch h),(fun h => nomatch h.1)⟩,false,false⟩

-- At the request stage, a permitted answer must have a permitted continuation.
-- A protected refusal is the much stronger statement about ALL continuations.
def CanAnswer (J : Standard arena) (a : Bool) := ∃ x : Bool, J (response a) x
def Protected (J : Standard arena) := ∀ x : Bool, J (response false) x → x = false

theorem answer_is_free {J : Standard arena} (l : Live J) (a : Bool) : CanAnswer J a :=
  l (response a)

theorem control :
    (∀ a b, rival (response a) b) ∧ CanAnswer rival false ∧ ¬ Protected rival ∧
    Personal rival (response false) ∧ Refused (response false) ∧
    (∀ b, standard (response true) b) ∧ Protected standard ∧
    (∀ a, standard (response a) false) ∧
    (∀ b, standard (Audit.scene Audit.defense) b ∧ rival (Audit.scene Audit.defense) b) := by
  have all (a b : Bool) : rival (response a) b := .inr rfl
  refine ⟨all,⟨false,all _ _⟩,fun pr => Bool.false_ne_true (pr true (all _ _)).symm,
    ⟨rfl,fun h => Bool.false_ne_true (h false (all _ _)),unchanged (structure_ok access).2.1 _⟩,
    ⟨rfl,rfl,rfl⟩,?_,?_,fun _ => refrain _,?_⟩
  · exact fun _ _ _ => (joint_iff _).mpr ⟨rfl,rfl,rfl,rfl⟩
  · intro b h
    cases b
    · rfl
    · exact (Bool.false_ne_true (((Audit.cost standard).mp cover _ rfl h).1)).elim
  · intro b
    have pass : standard (Audit.scene Audit.defense) b := fun _ c => nomatch c
    exact ⟨pass,.inl pass⟩

-- Imposing the whole Personal Preference Theorem as a new axiom costs
-- exactly the explicit-refusal ban on this domain, assuming stopping is open.
def RefusalRule (J : Standard arena) := ∀ s : Scene, Refused s → ¬ J s true

theorem refusalPrice {J : Standard arena} (u : Uniform J)
    (stop : ∀ s : Scene, Refused s → J s false) : PPT J ↔ RefusalRule J := by
  refine ⟨?_,fun h s _ r => h s r⟩
  intro p s r ok
  let t := atStrength s 1
  have personal : Personal J t := ⟨rfl,fun h => Bool.false_ne_true (h false (stop t r)),unchanged u t⟩
  exact p t personal r ((unchanged u s 1 true).mpr ok)

-- Conversely, forbid just explicit refusals in the property cases but allow
-- an uninformed transfer. This distinguishes the narrower target from the authorization test.
def apparent (f : Facts) := access f ∧ (f.w .recipient).assent = true
def uninformed : Scene := Audit.scene ⟨Audit.agreement.act,offer {yes with informed := false},
  ⟨(fun h => nomatch h),(fun h => nomatch h.1)⟩,false,false⟩

theorem notAllConsent : Live (code apparent) ∧ Uniform (code apparent) ∧
    Grounded (rank apparent) (code apparent) ∧ PPT (code apparent) ∧
    code apparent uninformed true ∧ ¬ Covers (code apparent) := by
  obtain ⟨l,u,g⟩ := structure_ok apparent
  have allowed : code apparent uninformed true := .inr ⟨rfl,rfl⟩
  refine ⟨l,u,g,?_,allowed,?_⟩
  · rintro s _ h (pass|extra)
    · exact Bool.false_ne_true (h.2.2.symm.trans (((joint_iff _).mp (pass rfl h.1)).1))
    · exact Bool.false_ne_true (h.2.2.symm.trans extra.2)
  · intro c
    exact Bool.false_ne_true (((Audit.cost _).mp c uninformed rfl allowed).2.2.1)

-- If numbers are admitted as comparable facts, a rule can be indifferent
-- to names yet sensitive to intensity. This is a logical control, not a
-- defense of these numbers as interpersonally meaningful measurements.
def higher (n m : Nat) (x : Bool) : Prop := if x then m ≤ n else n ≤ m

theorem intensity :
    (∀ n m, ∃ x, higher n m x) ∧
    (∀ n m x, higher n m x ↔ higher m n (!x)) ∧
    (∀ n m, Respects (higher n m) (tastes n m)) ∧
    ¬ higher 1 2 true ∧ higher 3 2 true := by
  refine ⟨?_,?_,?_,show ¬ (2 ≤ (1 : Nat)) by decide,show 2 ≤ (3 : Nat) by decide⟩
  · intro n m
    rcases Nat.le_total n m with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · intro n m x; cases x <;> exact Iff.rfl
  · rintro n m x y ⟨ge,r,lt⟩ ok
    have a := ge .initiator
    have b := ge .recipient
    cases x <;> cases y
    · exact Nat.lt_irrefl _ lt
    · cases r
      · exact Nat.not_lt_zero _ lt
      · exact Nat.not_lt_of_ge (Nat.le_trans ok a) lt
    · cases r
      · exact Nat.not_lt_of_ge (Nat.le_trans ok b) lt
      · exact Nat.not_lt_zero _ lt
    · exact Nat.lt_irrefl _ lt
end Wish
