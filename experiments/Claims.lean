import Practical
import Necessity
/- What follows from a public, impartial claim? These are sufficient
   descriptions of a public commitment, NOT definitions of moral truth. -/
set_option autoImplicit false
namespace Claims
open Universal Practical
variable {g : Arena} {I : Type} {F : Tests g I} {R : Rule g}

-- Fixed, two-valued answers to every question. Unlike mere unanimity,
-- the answer is also invariant under exchanging like subject cases.
abbrev Key (g : Arena) := g.Case → g.Question → Bool
def code (k : Key g) : Rule g := fun s a v => k s a = v
def Public (R : Rule g) := ∃ k : Key g,
    (∀ s a v, R s a v ↔ k s a = v) ∧
    ∀ s a t b, g.like s a t b → k s a = k t b

theorem consequences (h : Public R) : Complete R ∧ SameVerdicts R ∧
    (∀ s a, R s a true → R s a false → False) := by
  obtain ⟨k, tells, alike⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro s a
    cases e : k s a with
    | true => exact .inl ((tells s a true).mpr e)
    | false => exact .inr ((tells s a false).mpr e)
  · intro s a t b like v
    have eq := alike s a t b like
    exact (tells s a v).trans (Iff.trans
      ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩ (tells t b v).symm)
  · intro s a y n
    exact Bool.false_ne_true (((tells s a false).mp n).symm.trans ((tells s a true).mp y))

-- Give a critic the full public standard for ANSWERING, with a strict
-- reason favoring truth for every respondent. The question is about R.
def Correction (R : Rule g) (s : g.Case) :=
  ∃ (v : Bool → g.Question → Bool) (b : Bool → g.Question → Bool → Bool → Prop),
    Necessity.Accurate (fun a => R s a true) v ∧ Necessity.FavorsTruth v b ∧
    (∀ r t a x y, b r a x y ↔ b t a x y) ∧ Necessity.SharedReason b

theorem correction (h : Public R) (s : g.Case) (a : g.Question) : Correction R s := by
  obtain ⟨k, tells, _⟩ := h
  let v : Bool → g.Question → Bool := fun _ => k s
  let b : Bool → g.Question → Bool → Bool → Prop := fun _ q x y =>
    x = k s q ∧ y = !(k s q)
  have ok : Necessity.Accurate (fun q => R s q true) v := fun _ q => (tells s q true).symm
  have rank : Necessity.FavorsTruth v b := by
    intro r q
    refine ⟨⟨rfl,rfl⟩,fun reverse => ?_⟩
    have e : (!(k s q)) = k s q := reverse.1
    cases hq : k s q <;> rw [hq] at e <;> cases e
  exact ⟨v,b,ok,rank,fun _ _ _ _ _ => Iff.rfl,Necessity.shared_reason ok rank false a⟩

-- Exact unpacking of the prior premises (same types and quantifiers).
def P3 (F : Tests g I) (R : Rule g) := ∀ s a, R s a true → May (Joint F) s a
def P4 (F : Tests g I) (R : Rule g) := ∀ s a, R s a false → Purpose F s a

theorem packing : Certificates F R ↔ P3 F R ∧ P4 F R := by
  constructor
  · intro cert
    exact ⟨(certifies cert).1,cert.2⟩
  · rintro ⟨grants,bans⟩
    refine ⟨?_,bans⟩
    intro s a yes
    obtain ⟨p,ok,act⟩ := grants s a yes
    exact ⟨p,act,ok⟩

-- Stronger reading: accurate about compliance with the stipulated tests.
-- One grant per case and matching menus are additional, explicit inputs.
theorem semantic_route (matchFacts : Matched g) (h : Honors (Joint F) R)
    (option : ∀ s, ∃ a, R s a true) :
    Exchange F ∧ Live (Joint F) ∧ P3 F R ∧ UPB (Better F) R := by
  have e := from_matched matchFacts F
  have live : Live (Joint F) := by
    intro s
    obtain ⟨a, grant⟩ := option s
    obtain ⟨p, good, _⟩ := h.1 s a grant
    exact ⟨p,good⟩
  exact ⟨e,live,h.1,individual (standard e live (V := Honors (Joint F)) (fun _ r => r)) h⟩

-- A uniform single ground can be recovered if the test language ALREADY
-- names the conjunction. This is a condition on the vocabulary, not a
-- proof that an independent elementary end is thwarted in every violation.
def HasTotal (F : Tests g I) := ∃ i, ∀ s p, Meets F s p i ↔ Joint F s p

theorem with_total (live : Live (Joint F)) (total : HasTotal F) (h : Honors (Joint F) R) :
    Certificates F R := by
  obtain ⟨i,spec⟩ := total
  refine packing.mpr ⟨h.1,?_⟩
  intro s a ban
  obtain ⟨p,ok⟩ := live s
  exact ⟨i,⟨p,ok i⟩,fun q act good => h.2 s a ban ⟨q,(spec s q).mp good,act⟩⟩

-- Four separation tests. Two assignments s of people, three descriptions,
-- and two ways of making a partial submission. 'flawed' always means the
-- same thing: submit an incomplete file. 'fake' is fabrication.
inductive Task where | correct | flawed | fake
inductive Plan where | done | left | right | forged
open Plan

def kind : Plan → Task
  | done => .correct
  | left | right => .flawed
  | forged => .fake

def room : Arena := ⟨Bool,Task,fun _ => Plan,Bool × Plan,fun s p => (s,p),
    fun _ a p => kind p = a,fun _ a _ b => a = b⟩

def table (k : Task → Bool) : Rule room := code (g := room) (fun _ => k)

theorem offered (k : Task → Bool) : Public (table k) ∧ ∀ s, Correction (table k) s := by
  have pub : Public (table k) := ⟨fun _ => k,fun _ _ _ => Iff.rfl,
    fun _ _ _ _ e => congrArg k e⟩
  exact ⟨pub,fun s => correction pub s Task.correct⟩

def strictKey : Task → Bool | .correct => true | _ => false
def strict := table strictKey

theorem constant_exchange (f : Plan → Bool → Bool) :
    Exchange (g := room) (fun x => f x.2) := by
  intro s a t b e
  change a = b at e
  subst b
  exact ⟨fun p h => ⟨p,h,fun _ k => k⟩,fun p h => ⟨p,h,fun _ k => k⟩⟩

-- Two duties: secure both checks. In the second room no flawed
-- submission retains even the second check. Uniform bans do not reveal it.
def unequal : Tests room Bool := fun x i => match x.2 with
  | done => true
  | forged => false
  | left | right => if x.1 then false else i

theorem separates_P1 : Public strict ∧ Live (Joint unequal) ∧ Certificates unequal strict ∧
    Uniform (Joint unequal) ∧ ¬ Exchange unequal := by
  have cert : Certificates unequal strict := by
    constructor
    · intro s a y
      change strictKey a = true at y
      cases a <;> first | exact ⟨done,rfl,fun _ => rfl⟩ | cases y
    · intro s a n
      refine ⟨false,⟨done,rfl⟩,?_⟩
      intro p occ h
      change kind p = a at occ
      change strictKey a = false at n
      subst a
      cases p <;> cases s <;> first | exact Bool.false_ne_true h | cases n
  have uni : Uniform (Joint unequal) := by
    have eq : ∀ s a, May (Joint unequal) s a ↔ strict s a true := by
      intro s a
      refine ⟨?_, (certifies cert).1 s a⟩
      intro may
      exact ((consequences (offered strictKey).1).1 s a).resolve_right
        (fun ban => (certifies cert).2 s a ban may)
    intro s a t b alike
    exact (eq s a).trans (((consequences (offered strictKey).1).2.1 s a t b alike true).trans (eq t b).symm)
  refine ⟨(offered strictKey).1,fun _ => ⟨done,fun _ => rfl⟩,cert,uni,?_⟩
  intro e
  obtain ⟨q,occ,keep⟩ := (e false Task.flawed true Task.flawed rfl).1 left rfl
  have h := keep true rfl
  change kind q = Task.flawed at occ
  cases q <;> first | exact Bool.false_ne_true h | cases occ

-- The first requirement insists on a complete filing, the second on
-- non-filing of a complete file. Both individually possible, no joint
-- solution. The complete table grants nothing here; P3 is vacuous.
def conflict : Plan → Bool → Bool
  | done, i => i
  | _, i => !i
abbrev clash : Tests room Bool := fun x => conflict x.2

theorem separates_P2 : Public (table (fun _ => false)) ∧ Exchange clash ∧
    Certificates clash (table (fun _ => false)) ∧
    (∀ s i, ∃ p, Meets clash s p i) ∧ ¬ Live (Joint clash) := by
  refine ⟨(offered _).1,constant_exchange conflict,⟨?_,?_⟩,?_,?_⟩
  · intro s a h
    exact False.elim (Bool.false_ne_true h)
  · intro s a _
    cases a with
    | correct =>
      refine ⟨false,⟨left,rfl⟩,?_⟩
      intro p occ met
      change kind p = Task.correct at occ
      cases p <;> first | exact Bool.false_ne_true met | cases occ
    | flawed =>
      refine ⟨true,⟨done,rfl⟩,?_⟩
      intro p occ met
      change kind p = Task.flawed at occ
      cases p <;> first | exact Bool.false_ne_true met | cases occ
    | fake =>
      refine ⟨true,⟨done,rfl⟩,?_⟩
      intro p occ met
      change kind p = Task.fake at occ
      cases p <;> first | exact Bool.false_ne_true met | cases occ
  · intro s i
    cases i
    · exact ⟨left,rfl⟩
    · exact ⟨done,rfl⟩
  · intro live
    obtain ⟨p,h⟩ := live false
    cases p <;> first | exact Bool.false_ne_true (h true) | exact Bool.false_ne_true (h false)

-- Two independent checks: a different one is missed by each flawed plan.
def bothChecks : Plan → Bool → Bool
  | done, _ => true
  | left, i => i
  | right, i => !i
  | forged, _ => false
abbrev tests : Tests room Bool := fun x => bothChecks x.2

theorem only_good (s : room.Case) (p : room.Plan s) (ok : Joint tests s p) : p = done := by
  cases p <;> first | rfl | exact False.elim (Bool.false_ne_true (ok false)) |
                            exact False.elim (Bool.false_ne_true (ok true))

def lenient : Task → Bool | .fake => false | _ => true
-- A local license irrespective of the checks. Physically exercisable, not
-- a strong all-things-considered permission. That reading excludes this case.
theorem separates_P3 : Public (table lenient) ∧ Exchange tests ∧ Live (Joint tests) ∧
    P4 tests (table lenient) ∧ (∀ s a, ∃ p, room.occurs s a p) ∧ ¬ P3 tests (table lenient) := by
  refine ⟨(offered _).1,constant_exchange bothChecks,fun _ => ⟨done,fun _ => rfl⟩,?_,?_,?_⟩
  · intro s a ban
    change lenient a = false at ban
    cases a <;> try cases ban
    refine ⟨true,⟨done,rfl⟩,?_⟩
    intro p occ met
    change kind p = Task.fake at occ
    cases p <;> first | exact Bool.false_ne_true met | cases occ
  · intro s a
    cases a
    · exact ⟨done,rfl⟩
    · exact ⟨left,rfl⟩
    · exact ⟨forged,rfl⟩
  · intro h
    obtain ⟨p,ok,occ⟩ := h false Task.flawed rfl
    change kind p = Task.flawed at occ
    rw [only_good _ p ok] at occ
    cases occ

-- Even compliance-based permissions, full feasibility, impartiality and
-- the previous UPB conclusion do not imply the SINGLE-test quantifier.
theorem separates_P4 : Public strict ∧ Exchange tests ∧ Live (Joint tests) ∧
    P3 tests strict ∧ Honors (Joint tests) strict ∧ UPB (Better tests) strict ∧
    ¬ P4 tests strict := by
  have sound : Honors (Joint tests) strict := by
    constructor
    · intro s a y
      change strictKey a = true at y
      cases a <;> first | exact ⟨done,fun _ => rfl,rfl⟩ | cases y
    · rintro s a n ⟨p,ok,occ⟩
      change kind p = a at occ
      change strictKey a = false at n
      rw [only_good _ p ok] at occ
      subst a
      cases n
  have live : Live (Joint tests) := fun _ => ⟨done,fun _ => rfl⟩
  have e := constant_exchange bothChecks
  have upb := individual (standard e live (V := Honors (Joint tests)) (fun _ r => r)) sound
  refine ⟨(offered strictKey).1,e,live,sound.1,sound,upb,?_⟩
  intro h
  obtain ⟨i,_,ex⟩ := h false Task.flawed rfl
  cases i
  · exact ex right rfl rfl
  · exact ex left rfl rfl
end Claims
