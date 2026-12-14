import Enforcement
import Audit
set_option autoImplicit false
namespace Enforcement.Tests
open Direct Direct.Universal Direct.Audit

-- Distinguish asking whether the rule passes from testing its exercises.
theorem old_rival : UPB loosePrefer (report loose) ∧
    Supported loosePrefer (scene bike) true true ∧ ¬ Joint bike ∧
    ¬ ExerciseTest loosePrefer ∧ ¬ UPB prefer (report loose) := by
  have y : Supported loosePrefer (scene bike) true true :=
    public_answer changed_ranking.1 rival.2.2.2.1
  have n : ¬ Joint bike := fun j => Bool.false_ne_true ((joint_iff bike).mp j).1
  exact ⟨changed_ranking.1,y,n,fun t => n (t _ rfl y),rival.2.2.2.2.2.2.2⟩

theorem original_cost {b : Reason arena} {J : Standard arena} (u : UPB b (report J))
    (total : Complete (report J)) : ExerciseTest b ↔
    ∀ s : Scene, s.f.act.context = .initiated → J s true → Valid (s.f.w .recipient) :=
  (exercise_cost u total).trans (cost J)

theorem original_control : ExerciseTest prefer ∧ standard (scene defense) true ∧
    standard (scene defense) false ∧ ¬ Joint defense :=
  ⟨(exercise_cost result.1 complete).mpr cover,controls.2.2.2⟩

-- In the opposed bicycle example, use only the earlier psychological
-- test, not valid consent. Mere rule support still fails to ensure it.
theorem will_gap : Supported loosePrefer (scene bike) true true ∧
    (bike.w .recipient).assent = false ∧ ¬ Willable true ∧ Willable false :=
  ⟨old_rival.2.1,rfl,contrast⟩

-- A partial code can decline to answer the question. It can pass and
-- even satisfy the enforcement condition while making no explicit ban.
def silent : Rule arena := fun s a v => s.f = agreement ∧ a = true ∧ v = true
def exampleLink : Link arena := ⟨scene bike,true,scene agreement,true⟩

theorem silence : UPB prefer silent ∧ Warrant prefer silent exampleLink ∧
    silent exampleLink.other exampleLink.contrary true ∧
    ¬ silent (scene bike) true false ∧ ¬ Complete silent := by
  have missing (v : Bool) : ¬ silent (scene bike) true v := by
    intro h
    have eq : bike = agreement := h.1
    cases (show ConsentFact.noValidConsent = ConsentFact.open from
      congrArg (fun f : Facts => f.act.recipientFact) eq)
  refine ⟨⟨standard,live,uniform,ranked,?_,?_⟩,fun h => False.elim (missing true h),
    ⟨rfl,rfl,rfl⟩,missing false,fun t => (t (scene bike) true).elim (missing _) (missing _)⟩
  · rintro s _ ⟨e,rfl,_⟩
    apply (exercise _ _ _).mpr
    change Pass s.f true
    rw [e]; exact controls.2.1
  · exact fun _ _ h => False.elim (Bool.false_ne_true h.2.2)

-- Small application of the SAME abstract UPB test. These are separate
-- conditional choice menus, not a requirement to realize conflicting ends.
-- One bicycle, title and roles fixed; swap names by changing the Bool.
-- Keep = owner continues to withhold the bicycle; no active resistance.
-- Attempt and completed taking are both over that continuing refusal.
-- Guard is a response to the attempt, even if successful prevention means
-- there is never a completed taking. Transfer is a separate agreed case.
inductive Act where
  | keep | attempt | take | guard | transfer | falseRecord
open Act
abbrev Case := Bool × Act
def dispute : Arena where
  Case := Case
  Question := Bool
  Plan := fun _ => Bool
  Fact := Act × Bool
  facts := fun s p => (s.2,p)
  occurs := fun _ a p => p = a
  like := fun s a t b => s.2 = t.2 ∧ a = b

-- Separate factual determinacy and role symmetry from which comparison
-- really is justified. A false record of assent is always disallowed.
inductive Mode where | reciprocal | protectedUse | noResistance | compelledRelease

def allowed (m : Mode) : Act → Bool
  | falseRecord => false
  | keep => match m with | .compelledRelease => false | _ => true
  | attempt | take => match m with | .protectedUse => false | _ => true
  | Act.guard => match m with | .noResistance | .compelledRelease => false | _ => true
  | transfer => true

def ok (m : Mode) (a : Act) (p : Bool) := p = false ∨ allowed m a = true
def rank (m : Mode) : Reason dispute := fun x y => ok m x.1 x.2 ∧ ¬ ok m y.1 y.2
def policy (m : Mode) : Standard dispute := fun s p => ok m s.2 p
def code (m : Mode) : Rule dispute := fun s a v =>
  match v with | true => ok m s.2 a | false => ¬ ok m s.2 a

theorem may_iff (m : Mode) (s : Case) (a : Bool) :
    May (policy m) s a ↔ ok m s.2 a := by
  constructor
  · rintro ⟨_,h,rfl⟩; exact h
  · exact fun h => ⟨a,h,rfl⟩

theorem passes (m : Mode) : UPB (rank m) (code m) ∧ Complete (code m) := by
  refine ⟨⟨policy m,fun _ => ⟨false,.inl rfl⟩,?_,⟨?_,?_⟩,?_,?_⟩,?_⟩
  · rintro s a t _ ⟨e,rfl⟩
    exact (may_iff m s a).trans ((show ok m s.2 a ↔ ok m t.2 a from by rw [e]).trans
      (may_iff m t a).symm)
  · exact fun _ _ h _ step => step.2 h
  · exact fun _ _ miss => ⟨false,.inl rfl,.one ⟨.inl rfl,miss⟩⟩
  · exact fun s a h => (may_iff m s a).mpr h
  · exact fun s a h y => h ((may_iff m s a).mp y)
  · intro s a
    change ok m s.2 a ∨ ¬ ok m s.2 a
    unfold ok; exact Decidable.em _

def link (i : Bool) (a c : Act) : Link dispute := ⟨(i,a),true,(i,c),true⟩
def optional (m : Mode) (i : Bool) (a : Act) :=
  code m (i,a) true true ∧ code m (i,a) false true

def duty (r : Rule dispute) (i : Bool) (a : Act) :=
  r (i,a) true false ∧ r (i,a) false true

-- The liberty here is to continue withholding, not a right to succeed.
-- Totality supplies the express ban; liveness then gives abstention.
theorem no_override {b : Reason dispute} {r : Rule dispute} (i : Bool)
    (u : UPB b r) (total : Complete r) (free : r (i,keep) true true)
    (w : ∀ a, a = attempt ∨ a = take → Warrant b r (link i a keep)) :
    duty r i attempt ∧ duty r i take := by
  have one (a : Act) (t : a = attempt ∨ a = take) : duty r i a := by
    have ban : r (i,a) true false := explicit_ban u total (w a t) free
    obtain ⟨J,live,_,_,hon⟩ := u
    refine ⟨ban,(total _ _).resolve_right ?_⟩
    intro no
    obtain ⟨p,h⟩ := live (i,a)
    cases p with
    | true => exact hon.2 _ _ ban ⟨true,h,rfl⟩
    | false => exact hon.2 _ _ no ⟨false,h,rfl⟩
  exact ⟨one _ (.inl rfl),one _ (.inr rfl)⟩

-- Apply both warrants to the very same rule. Neither implies that a
-- permitted enforcer must intervene. No link is assigned to a gift.
def links (m : Mode) (i : Bool) :=
  (∀ a, a = attempt ∨ a = take → Warrant (rank m) (code m) (link i a keep)) ∧
  Warrant (rank m) (code m) (link i guard attempt)

theorem protected_case (i : Bool) : links .protectedUse i ∧
    code .protectedUse (i,keep) true true ∧ optional .protectedUse i guard ∧
    optional .protectedUse i transfer ∧ duty (code .protectedUse) i attempt ∧
    duty (code .protectedUse) i take := by
  have free : code .protectedUse (i,keep) true true := .inr rfl
  have ban : code .protectedUse (i,attempt) true false := by
    rintro (h|h) <;> cases h
  have w : links .protectedUse i := by
    constructor
    · intro a t
      rcases t with rfl|rfl <;> rintro (h|h) <;> cases h
    · exact fun _ => public_answer (passes .protectedUse).1 ban
  exact ⟨w,free,⟨.inr rfl,.inl rfl⟩,⟨.inr rfl,.inl rfl⟩,
    no_override i (passes _).1 (passes _).2 free w.1⟩

theorem reciprocal_case (i : Bool) :
    optional .reciprocal i keep ∧ optional .reciprocal i attempt ∧
    optional .reciprocal i take ∧ optional .reciprocal i guard ∧
    optional .reciprocal i transfer ∧ code .reciprocal (i,falseRecord) true false ∧
    ¬ Warrant (rank .reciprocal) (code .reciprocal) (link i take keep) ∧
    ¬ Warrant (rank .reciprocal) (code .reciprocal) (link i guard attempt) := by
  refine ⟨⟨.inr rfl,.inl rfl⟩,⟨.inr rfl,.inl rfl⟩,⟨.inr rfl,.inl rfl⟩,
    ⟨.inr rfl,.inl rfl⟩,⟨.inr rfl,.inl rfl⟩,?_,?_,?_⟩
  · rintro (h|h) <;> cases h
  · exact fun w => exclude_grant (passes _).1 w (.inr rfl) (.inr rfl)
  · exact fun w => exclude_grant (passes _).1 w (.inr rfl) (.inr rfl)

-- Denying active resistance alone does not deny quiet withholding.
theorem distinct (i : Bool) : code .noResistance (i,guard) true false ∧
    code .noResistance (i,keep) true true ∧
    Warrant (rank .noResistance) (code .noResistance) (link i take guard) ∧
    ¬ Warrant (rank .noResistance) (code .noResistance) (link i take keep) := by
  have n : code .noResistance (i,guard) true false := by rintro (h|h) <;> cases h
  exact ⟨n,.inr rfl,fun _ => public_answer (passes _).1 n,
    fun w => exclude_grant (passes _).1 w (.inr rfl) (.inr rfl)⟩

-- Dropping the liberty test: this code says the owner must not withhold.
-- The links pass, and the taker may act OR abstain. It is not a claim
-- that coerced compliance would be consent.
theorem without_liberty (i : Bool) : links .compelledRelease i ∧
    code .compelledRelease (i,keep) true false ∧ optional .compelledRelease i take := by
  have n : code .compelledRelease (i,keep) true false := by rintro (h|h) <;> cases h
  refine ⟨⟨fun _ _ _ => public_answer (passes _).1 n,?_⟩,n,⟨.inr rfl,.inl rfl⟩⟩
  rintro (h|h) <;> cases h

end Enforcement.Tests
