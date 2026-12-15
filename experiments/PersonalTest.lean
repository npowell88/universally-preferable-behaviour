import Ideas
import Recheck
/-! The question concerns the method of satisfying a wish, not the mere wish.
No setting in this file assumes Covers, Priority or that a code is morally true. -/
set_option autoImplicit false
namespace Wish
open Direct Direct.Universal Challenge

-- 0 = no desire; positive natural numbers = possible strengths. The existing
-- scene records presence, not intensity. We test richer policies separately.
def atStrength (s : Scene) (n : Nat) : Scene := {s with wants := decide (0 < n)}
variable {J : Standard arena} {B : Reason arena}

theorem unchanged (u : Uniform J) (s : Scene) (n : Nat) (b : Bool) :
    J (atStrength s n) b ↔ J s b :=
  (exercise J _ _).symm.trans ((u (atStrength s n) b s b ⟨rfl,rfl⟩).trans (exercise J s b))

-- A claim to prevail means every allowed outcome realizes it. Two
-- incompatible claims cannot both hold. Liberty to try is not such a claim.
def Owed (J : Standard arena) (s : Scene) (b : Bool) := ∀ x : Bool, J s x → x = b

theorem incompatible (l : Live J) (s : Scene) : ¬ (Owed J s true ∧ Owed J s false) := by
  obtain ⟨x,h⟩ := l s
  exact fun p => Bool.false_ne_true ((p.2 x h).symm.trans (p.1 x h))

theorem neither (l : Live J) (s : Scene) (equal : Owed J s true ↔ Owed J s false) :
    ¬ Owed J s true ∧ ¬ Owed J s false :=
  ⟨fun h => incompatible l s ⟨h,equal.mp h⟩,fun h => incompatible l s ⟨equal.mpr h,h⟩⟩

-- The actor wants the result, satisfaction is not owed, and the desire
-- does not grant or revoke any permission. Does NOT say no one owes restraint.
def Personal (J : Standard arena) (s : Scene) := s.wants = true ∧ ¬ Owed J s true ∧
  ∀ n b, J (atStrength s n) b ↔ J s b

-- Narrow scope sufficient to test a universal thesis. The performance in
-- this scene is an actual deprivation, not an offer, a question or an attempt.
def Refused (s : Scene) := s.f.act.context = .initiated ∧
  s.f.act.kind = .takingAnothersProperty ∧ (s.f.w .recipient).assent = false

def PPT (J : Standard arena) := ∀ s : Scene, Personal J s → Refused s → ¬ J s true

theorem granted_without_wish (s : Scene) (p : Personal J s) :
    J s true ↔ J (atStrength s 0) true := (p.2.2 0 true).symm

-- If 'personal' is read as a tie on the *method itself*, the opposite follows!
theorem method_tie (g : Grounded B J) (s : Scene)
    (d : ∀ b : Bool, J s b ∨ ¬ J s b) (tie : ∀ a b : Bool, ¬ B (s.f,a) (s.f,b)) : ∀ b : Bool, J s b := by
  intro b
  -- Grounded uses a negative hypothesis. Supply a local decision explicitly.
  have stable : ∀ x y : Bool, ¬ Improves (Step B s) x y := by
    intro x y path
    cases path with
    | one h => exact tie _ _ h
    | more h _ => exact tie _ _ h
  rcases d b with ok|bad
  · exact ok
  exfalso
  obtain ⟨q,_,c⟩ := g.2 s b bad
  exact stable q b c

-- A checked answer to 'Does this standard permit this choice?' reports
-- the actual permission. Agreement about a verdict is not assent to the act.
abbrev Query := Scene × Bool
def Correct (J : Standard arena) (q : Query) (v : Bool) :=
  if v then J q.1 q.2 else ¬ J q.1 q.2

def test (J : Standard arena) : Procedure Person Query Unit :=
  ⟨fun _ q v _ => Correct J q v, fun _ q x y => Correct J q x ∧ ¬ Correct J q y⟩

theorem answers (s : Scene) (v : Bool) (r : Person) :
    Backed (test J) r (s,true) v ↔ Correct J (s,true) v :=
  ⟨fun h => h.elim fun _ p => p, fun p => ⟨(),p⟩⟩

theorem checking (J : Standard arena) : Recheck (test J) ∧ Coherent (test J) ∧ Weight (test J) := by
  refine ⟨fun _ _ _ _ e h => ⟨e,h⟩,?_,?_⟩
  · rintro _ q x y ⟨_,hx⟩ ⟨_,hy⟩
    cases x <;> cases y
    · rfl
    · exact (hx hy).elim
    · exact (hy hx).elim
    · rfl
  · rintro _ _ _ _ ⟨_,good⟩ bad
    exact ⟨⟨good,fun p => bad ⟨(),p⟩⟩,fun h => bad ⟨(),h.1⟩⟩

theorem subjects (u : Uniform J) : Transport (test J)
    (fun q t => q.1.f = t.1.f ∧ q.2 = t.2) := by
  rintro _ ⟨s,b⟩ ⟨t,c⟩ v _ ⟨e,k⟩ h
  have eq : J s b ↔ J t c := (exercise J s b).symm.trans
    ((u s b t c ⟨e,k⟩).trans (exercise J t c))
  cases v
  · exact ⟨(),fun ok => h (eq.mpr ok)⟩
  · exact ⟨(),eq.mp h⟩

-- Parameterized standards. Exempt permits the taking despite refusal.
-- Other actions keep the reference policy as a control; no blanket authorization requirement.
def Accept (exempt : Facts → Prop) (f : Facts) (b : Bool) := Pass f b ∨ exempt f
def code (e : Facts → Prop) : Standard arena := fun s b => Accept e s.f b
def rank (e : Facts → Prop) : Reason arena := fun x y => Accept e x.1 x.2 ∧ ¬ Accept e y.1 y.2

theorem structure_ok (e : Facts → Prop) : Live (code e) ∧ Uniform (code e) ∧
    Grounded (rank e) (code e) := by
  have stop (s : Scene) : code e s false := .inl (refrain s.f)
  refine ⟨fun s => ⟨false,stop s⟩,?_,⟨?_,?_⟩⟩
  · rintro s a t b ⟨eq,rfl⟩
    apply (exercise (code e) s a).trans
    apply Iff.trans _ (exercise (code e) t a).symm
    change Accept e s.f a ↔ Accept e t.f a
    rw [eq]
  · exact fun _ _ h _ step => step.2 h
  · exact fun s _ bad => ⟨false,stop s,.one ⟨stop s,bad⟩⟩

def access (f : Facts) := f.act.kind = .takingAnothersProperty
abbrev rival := code access
def bike := Audit.scene Ideas.ordinaryBike

theorem grants (s : Scene) (h : Refused s) (b : Bool) : rival s b := .inr h.2.1

theorem total : Complete (report rival) := by
  intro s b
  cases k : s.f.act.kind with
  | takingAnothersProperty => exact .inl (.inr k)
  | sexualContact | premeditatedKilling | bodilyForce =>
    rcases complete s b with h|h
    · exact .inl (.inl h)
    · exact .inr (fun p => Or.elim p h (fun e => by unfold access at e; rw [k] at e; cases e))

-- Same J, same taking, same checked question. No savings; Bob explicitly
-- refuses, correctly reports the grant, and is not obliged to yield the result.
theorem joint_countermodel :
    Live rival ∧ Uniform rival ∧ Grounded (rank access) rival ∧
    UPB (rank access) (report rival) ∧ Complete (report rival) ∧
    Recheck (test rival) ∧ Coherent (test rival) ∧ Weight (test rival) ∧ Shared (test rival) ∧
    Transport (test rival) (fun q t => q.1.f = t.1.f ∧ q.2 = t.2) ∧
    (∀ r, Backed (test rival) r (bike,true) true ∧ ¬ Backed (test rival) r (bike,true) false) ∧
    Refused bike ∧ bike.f.savesResources = false ∧ Personal rival bike ∧
    (∀ n b, rival (atStrength bike n) b) ∧ ¬ Owed rival bike false ∧
    ¬ rival (Audit.scene Audit.child) true ∧ ¬ PPT rival ∧ ¬ Covers rival := by
  obtain ⟨l,u,g⟩ := structure_ok access
  obtain ⟨re,co,we⟩ := checking rival
  have no : Refused bike := ⟨rfl,rfl,rfl⟩
  have yes := grants bike no
  have p : Personal rival bike := ⟨rfl,fun h => Bool.false_ne_true (h false (yes false)),unchanged u bike⟩
  have h : Backed (test rival) .bob (bike,true) true := ⟨(),yes true⟩
  refine ⟨l,u,g,reports l u g,total,re,co,we,correction re co we h,subjects u,
    same_question re co h,no,rfl,p,fun n b => (unchanged u bike n b).mpr (yes b),
    fun o => Bool.false_ne_true (o true (yes true)).symm,?_,fun t => t bike p no (yes true),?_⟩
  · rintro (pass|k)
    · exact Audit.rival.2.2.2.2.2.1 (.inl pass)
    · exact nomatch k
  · intro c
    exact Bool.false_ne_true (((Audit.cost rival).mp c bike no.1 (yes true)).1)

-- The very same Personal and Refused predicates can coexist with a ban.
theorem alternative : PPT standard ∧ Personal standard bike ∧ Refused bike ∧ Duty standard bike := by
  have t : PPT standard := by
    intro s _ h ok
    exact Bool.false_ne_true (h.2.2.symm.trans (((Audit.cost standard).mp cover s h.1 ok).1))
  have p : Personal standard bike := ⟨rfl,fun h => Bool.false_ne_true (h false (refrain _)),unchanged uniform bike⟩
  have no : Refused bike := ⟨rfl,rfl,rfl⟩
  exact ⟨t,p,no,only_refrain live bike (t bike p no)⟩
end Wish
