import UPBPaper
/-!
# General bans and the exchange example

This appendix is downstream of the main proof. It shares the definitions of
UPB and preferability but supplies its own cases and grounds. In the proofs
below `p4` names a hypothesis of compliance with the non-imposition constraint.
-/
set_option autoImplicit false
namespace UPBPaper
namespace Universal
def Copy (g : Arena) (s : g.Case) (a : g.Question) (t : g.Case) (b : g.Question) :=
  ∀ p, ∃ q, g.facts s p = g.facts t q ∧ (g.occurs s a p ↔ g.occurs t b q)

def Matched (g : Arena) := ∀ s a t b, g.like s a t b →
  Copy g s a t b ∧ Copy g t b s a
end Universal

namespace P4Standard
open Universal
variable {g : Arena} {R : Type} {d : Data g R} {J : Standard g}

def respects (d : Data g R) (J : Standard g) := ∀ s p, J s p → safe d s p

def eligible (d : Data g R) (J : Standard g) := Live J ∧ Uniform J ∧ respects d J

theorem compare {s : g.Case} {p q : g.Plan s} (good : safe d s q) (bad : ¬ safe d s p) :
    Step (better d) s q p := ⟨fun r _ => good r,fun rev => bad (fun r => rev r (good r))⟩

theorem stable {s : g.Case} {p : g.Plan s} (h : safe d s p) : Stable (better d) s p :=
  fun _ step => step.2 (fun r _ => h r)

theorem public_standard (m : Matched g) (live : Live (safe d)) :
    eligible d (safe d) ∧ Grounded (better d) (safe d) := by
  have move : ∀ s a t b, Copy g s a t b → May (safe d) s a → May (safe d) t b := by
    rintro s a t b copy ⟨p,ok,occ⟩
    obtain ⟨q,eq,same⟩ := copy p
    exact ⟨q,fun r => show meets d (g.facts t q) r from eq ▸ ok r,same.mp occ⟩
  refine ⟨⟨live,fun s a t b h => ⟨move s a t b (m s a t b h).1,
    move t b s a (m s a t b h).2⟩,fun _ _ ok => ok⟩,fun _ _ h => stable h,?_⟩
  intro s p bad
  obtain ⟨q,good⟩ := live s
  exact ⟨q,good,.one (compare good bad)⟩

-- A negative duty: every live, uniform P4 standard excludes it.
def necessaryBan (d : Data g R) (s : g.Case) (a : g.Question) :=
  ∀ K, eligible d K → ¬ May K s a

theorem grow (h : respects d J) {s : g.Case} {a : g.Question} :
    May J s a → May (safe d) s a := fun ⟨p,ok,occ⟩ => ⟨p,h s p ok,occ⟩

theorem ban_iff (m : Matched g) (live : Live (safe d)) (s : g.Case) (a : g.Question) :
    necessaryBan d s a ↔ ∀ p, g.occurs s a p → ¬ safe d s p := by
  constructor
  · exact fun n p here ok => n _ (public_standard m live).1 ⟨p,ok,here⟩
  · exact fun no _ e ⟨p,ok,here⟩ => no p here (e.2.2 _ _ ok)

theorem prefer_abstaining (m : Matched g) (live : Live (safe d)) {s : g.Case} {a : g.Question}
    (n : necessaryBan d s a) : ∃ q, safe d s q ∧ ¬ g.occurs s a q ∧
      ∀ p, g.occurs s a p → Step (better d) s q p := by
  obtain ⟨q,ok⟩ := live s
  have bad := (ban_iff m live s a).mp n
  exact ⟨q,ok,fun act => bad q act ok,fun p act => compare ok (bad p act)⟩

-- One rule can combine all required exclusions, without committing on
-- choices left undecided. This validates a negative rule, not silence as a ban.
def prohibitions (d : Data g R) : Rule g := fun s a v => v = false ∧ necessaryBan d s a

theorem negative_upb (m : Matched g) (live : Live (safe d)) : UPB (better d) (prohibitions d) := by
  obtain ⟨e,o⟩ := public_standard m live
  exact ⟨safe d,live,e.2.1,o,fun _ _ x => False.elim (Bool.noConfusion x.1),
    fun _ _ x => x.2 _ e⟩

def maximal (d : Data g R) (J : Standard g) :=
  ∀ K, eligible d K → ∀ s a, May K s a → May J s a

theorem largest (d : Data g R) : maximal d (safe d) := fun _ e _ _ => grow e.2.2

-- If a permission with a P4-safe exercise is banned, UPB under THIS
-- comparison cannot hold: the safe exercise is undefeated.
theorem no_extra_ban {r : Rule g} (upb : UPB (better d) r) {s : g.Case} {a : g.Question}
    (ban : r s a false) : ¬ May (safe d) s a := by
  rintro ⟨p,ok,act⟩
  obtain ⟨K, _, _, grounded, honors⟩ := upb
  have bad : ¬ K s p := fun h => honors.2 s a ban ⟨p,h,act⟩
  obtain ⟨q,_,path⟩ := grounded.2 s p bad
  cases path with
  | one step => exact stable ok _ step
  | more step _ => exact stable ok _ step

theorem positive_upb (m : Matched g) (live : Live (safe d)) (p4 : respects d J)
    (free : maximal d J) : UPB (better d) (report J) := by
  obtain ⟨e,o⟩ := public_standard m live
  exact ⟨safe d,live,e.2.1,o,fun _ _ => grow p4,fun s a no y => no (free _ e s a y)⟩

theorem price (m : Matched g) (live : Live (safe d)) (p4 : respects d J)
    (total : Complete (report J)) : UPB (better d) (report J) ↔ maximal d J := by
  refine ⟨?_,positive_upb m live p4⟩
  intro upb K e s a ok
  rcases total s a with yes|no
  · exact yes
  · exact False.elim (no_extra_ban upb no (grow e.2.2 ok))
end P4Standard

/- Can the same constraint applied to interventions against peaceful conduct
   deliver permissions? These are EXTRA premises. A ban is not by definition
   a right of enforcement, and labels are not independent grounds. -/
set_option autoImplicit false
namespace Enforcement
open Universal P4Standard
variable {g : Arena} {R : Type} {d : Data g R} {J : Standard g}

-- A response may be in a DIFFERENT context, with actor and affected roles
-- reversed. It must target the specified occurrence, not some other version.
abbrev Response (g : Arena) := (s : g.Case) → g.Question → g.Plan s →
  (t : g.Case) → g.Plan t → Prop
variable {E : Response g}

def available (E : Response g) (J : Standard g) (s : g.Case) (a : g.Question)
    (p : g.Plan s) := ∃ t q, E s a p t q ∧ J t q

def enforceable (E : Response g) (J : Standard g) :=
  ∀ s a, ¬ May J s a → ∀ p, g.occurs s a p → available E J s a p

-- For a PARTICULAR candidate performance: any response of the type at issue
-- would itself impose on someone without a separate justification.
def protectedFrom (d : Data g R) (E : Response g) (s : g.Case) (a : g.Question)
    (p : g.Plan s) := ∀ t q, E s a p t q → ∃ r, d.imposed (g.facts t q) r ∧ ¬ d.ground (g.facts t q) r

theorem shield (p4 : respects d J) {s : g.Case} {a : g.Question} {p : g.Plan s}
    (plain : protectedFrom d E s a p) : ¬ available E J s a p := by
  rintro ⟨t,q,prevents,ok⟩
  obtain ⟨r,imp,no⟩ := plain t q prevents
  exact no (p4 t q ok r imp)

-- Local conclusion does not require the permission of all peaceful plans.
theorem liberty (p4 : respects d J) (enf : enforceable E J) {s : g.Case} {a : g.Question}
    (total : May J s a ∨ ¬ May J s a) {p : g.Plan s} (act : g.occurs s a p)
    (plain : protectedFrom d E s a p) : May J s a :=
  total.resolve_right (fun ban => shield p4 plain (enf s a ban p act))

-- No blanket remedy: a particular acceptable way of stopping a particular
-- violation follows only from the strong enforceability premise.
theorem response (p4 : respects d J) (enf : enforceable E J) {s : g.Case} {a : g.Question}
    (bad : ∀ p, g.occurs s a p → ¬ safe d s p) {p : g.Plan s} (act : g.occurs s a p) :
    available E J s a p :=
  enf s a (fun ⟨q,ok,occ⟩ => bad q occ (p4 s q ok)) p act

-- A *global* application needs a global exclusion of other grounds. Local
-- case knowledge about one voluntary trade does not supply this premise.
theorem upb (m : Matched g) (live : Live (safe d)) (p4 : respects d J)
    (total : Complete (report J)) (enf : enforceable E J)
    (only : ∀ s a p, g.occurs s a p → safe d s p → protectedFrom d E s a p) :
    UPB (better d) (report J) := by
  apply positive_upb m live p4
  rintro K e s a ⟨p,ok,act⟩
  exact liberty p4 enf (total s a) act (only s a p act (e.2.2 s p ok))

-- Cost of the bridge for a particular protected option: the conditional
-- claim that this ban could be enforced is equivalent to permission here.
theorem price_at (p4 : respects d J) {s : g.Case} {a : g.Question} {p : g.Plan s}
    (total : May J s a ∨ ¬ May J s a) (plain : protectedFrom d E s a p) :
    ((¬ May J s a) → available E J s a p) ↔ May J s a :=
  ⟨fun h => total.resolve_right (fun n => shield p4 plain (h n)),
    fun yes no => False.elim (no yes)⟩
end Enforcement

namespace Criteria
def Optional {A : Type} (P : A → Prop) (a : A) := P a ∧ ∃ b, P b ∧ b ≠ a
end Criteria

/- A nonempty, symmetric menu. No domain-wide assertion that any real
   intervention is proportionate. Each modeled stop is the one specified
   necessary, targeted intervention; it imposes on the original actor.
   A stop of an ungrounded intrusion gets an independent basis by hypothesis.
   This recursion reads the event, never the policy. -/
set_option autoImplicit false
namespace Exchange
open Universal P4Standard Enforcement
inductive Choice where
  | ownUse | decline | gift | trade | keepPromise | associate | leave | abstain
open Choice
inductive Intrusion where
  | attack | take | forcedLabor | deceptiveTaking | coercion
open Intrusion
inductive Act where
  | free (c : Choice)
  | invade (i : Intrusion)
  | stop (a : Act)
open Act

def imposed : Act → Prop | free _ => False | _ => True
-- Exposure = an invasion, or a stop without a qualifying prior threat.
def exposed : Act → Bool
  | free _ => false
  | invade _ => true
  | stop a => !(exposed a)
def basis : Act → Prop | stop a => exposed a = true | _ => False

-- Boolean case = who fills the initial actor role. Single question per act.
def g : Arena := ⟨Bool, Act, fun _ => Act, Act, fun _ p => p,
  fun _ a p => p = a, fun _ a _ b => a = b⟩
def data : Data g Unit := ⟨fun x _ => imposed x,fun x _ => basis x⟩
def block : Response g := fun s _ p t q => t = !s ∧ q = stop p
abbrev good := safe data
abbrev banned (s : Bool) (a : Act) := necessaryBan data s a

theorem copying : Matched g := by
  rintro s a t b h
  change a = b at h
  subst b
  exact ⟨fun p => ⟨p,rfl,Iff.rfl⟩,fun p => ⟨p,rfl,Iff.rfl⟩⟩

theorem compliant (s : Bool) (a : Act) : good s a ↔ exposed a = false := by
  cases a with
  | free _ => exact ⟨fun _ => rfl,fun _ _ imp => imp.elim⟩
  | invade _ => exact ⟨fun h => False.elim (h () trivial),fun h => Bool.noConfusion h⟩
  | stop x =>
    change (∀ _ : Unit, True → exposed x = true) ↔ (!(exposed x)) = false
    cases exposed x
    · exact ⟨fun h => Bool.noConfusion (h () trivial),fun h => Bool.noConfusion h⟩
    · exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩

theorem exists_plan : Live good := fun s => ⟨free abstain,(compliant s _).mpr rfl⟩

theorem membership (J : Standard g) (s : Bool) (a : Act) : May J s a ↔ J s a := by
  constructor
  · rintro ⟨p,ok,h⟩
    change p = a at h
    exact h ▸ ok
  · exact fun ok => ⟨a,ok,rfl⟩

theorem whole : Complete (report good) := by
  intro s a
  cases h : exposed a with
  | false => exact .inl ((membership good s a).mpr ((compliant s a).mpr h))
  | true => exact .inr (fun yes => Bool.false_ne_true
      (((compliant s a).mp ((membership good s a).mp yes)).symm.trans h))

-- No extra independent reason to block a safe act, not even for an
-- objection to a peaceful refusal. This is a substantive case assumption.
theorem stopping (s : g.Case) (a : g.Question) (p : g.Plan s)
    (_ : g.occurs s a p) (ok : good s p) : protectedFrom data block s a p := by
  rintro t q ⟨_,eq⟩
  change q = stop p at eq
  subst q
  exact ⟨(),trivial,fun b => Bool.false_ne_true (((compliant s p).mp ok).symm.trans b)⟩

-- Treating a merely desired override as an ungrounded invasion.
theorem negatives (s : Bool) :
    (∀ i, banned s (invade i)) ∧ (∀ c, banned s (stop (free c))) := by
  constructor
  · intro i K e yes
    exact e.2.2 s (invade i) ((membership K s _).mp yes) () trivial
  · intro c K e yes
    exact Bool.false_ne_true (e.2.2 s (stop (free c)) ((membership K s _).mp yes) () trivial)

-- More than a conditional exclusion: one universally preferable negative
-- rule with the original comparison type. Simultaneous compliance exists.
theorem negative_rule : Live good ∧ UPB (better data) (prohibitions data) :=
  ⟨exists_plan,negative_upb copying exists_plan⟩

theorem good_enforces : enforceable block good := by
  intro s a no p act
  have n : ¬ good s p := fun h => no ⟨p,h,act⟩
  refine ⟨!s,stop p,⟨rfl,rfl⟩,?_⟩
  apply (compliant (!s) (stop p)).mpr
  change (!(exposed p)) = false
  cases v : exposed p with
  | true => rfl
  | false => exact False.elim (n ((compliant s p).mpr v))

-- In this explicit menu the remedy condition and the positive conclusion
-- have exactly the same cost under P4 and determinate permissions.
theorem exact_cost {J : Standard g} (p4 : respects data J) (total : Complete (report J)) :
    enforceable block J ↔ maximal data J := by
  constructor
  · intro h
    exact (price copying exists_plan p4 total).mp (Enforcement.upb copying exists_plan p4 total h stopping)
  · intro mx s a no p act
    have deny : ¬ May good s a := fun yes => no (mx good (public_standard copying exists_plan).1 s a yes)
    obtain ⟨t,q,reply,ok⟩ := good_enforces s a deny p act
    exact ⟨t,q,reply,(membership J t q).mp
      (mx good (public_standard copying exists_plan).1 t q ((membership good t q).mpr ok))⟩

theorem rights {J : Standard g} (p4 : respects data J) (total : Complete (report J))
    (enf : enforceable block J) (s : Bool) :
    (∀ c, J s (free c)) ∧ (∀ i, Criteria.Optional (J s) (stop (invade i))) ∧
    (∀ i, ¬ J s (invade i)) ∧ UPB (better data) (report J) := by
  have max := (exact_cost p4 total).mp enf
  have all : ∀ a, exposed a = false → J s a := fun a h =>
    (membership J s a).mp (max good (public_standard copying exists_plan).1 s a
      ((membership good s a).mpr ((compliant s a).mpr h)))
  exact ⟨fun _ => all _ rfl,fun _ => ⟨all _ rfl,free abstain,all _ rfl,fun h => Act.noConfusion h⟩,
    fun _ ok => p4 s _ ok () trivial,positive_upb copying exists_plan p4 max⟩

-- Nonconstant rival with the same descriptive facts, grounds, P4, two
-- persons, full determinate answers and affirmative alternatives. It refuses
-- trade and all interventions, including defense. No license to enforce it.
def narrow : Standard g := fun _ a => a = free abstain ∨ a = free decline ∨ a = free gift

theorem narrow_test : eligible data narrow ∧ Complete (report narrow) ∧
    (∀ s, narrow s (free gift) ∧ narrow s (free decline) ∧ ¬ narrow s (free trade) ∧
      ¬ narrow s (stop (invade attack))) ∧
    ¬ enforceable block narrow ∧ ¬ UPB (better data) (report narrow) := by
  have p4 : respects data narrow := by
    rintro s a (e|e|e) <;> subst a <;> exact (compliant s _).mpr rfl
  have full : Complete (report narrow) := by
    intro s a
    have b : narrow s a ∨ ¬ narrow s a := by
      change Act at a
      cases a with
      | free c =>
        cases c <;> first | exact .inl (.inl rfl) | exact .inl (.inr (.inl rfl)) |
          exact .inl (.inr (.inr rfl)) | right; rintro (e|e|e) <;> cases e
      | _ => right; rintro (e|e|e) <;> cases e
    exact b.imp (membership _ s a).mpr (fun n y => n ((membership _ s a).mp y))
  have deny : ¬ May narrow false (free trade) := by
    intro yes
    rcases (membership _ _ _).mp yes with e|e|e <;> cases e
  have notUPB : ¬ UPB (better data) (report narrow) := fun ok =>
    no_extra_ban ok (s := false) (a := free trade) deny ⟨free trade,(compliant _ _).mpr rfl,rfl⟩
  refine ⟨⟨fun _ => ⟨free abstain,.inl rfl⟩,?_,p4⟩,full,?_,
    fun h => notUPB (Enforcement.upb copying exists_plan p4 full h stopping),notUPB⟩
  · intro s a t b h
    change a = b at h
    subst b
    exact ⟨fun y => (membership narrow t a).mpr ((membership narrow s a).mp y),
      fun y => (membership narrow s a).mpr ((membership narrow t a).mp y)⟩
  · intro s
    exact ⟨.inr (.inr rfl),.inr (.inl rfl),fun y => deny ((membership _ _ _).mpr y),by
      rintro (h|h|h) <;> cases h⟩

end Exchange

namespace Synthesis
open Universal P4Standard Enforcement Exchange Exchange.Act Exchange.Choice Exchange.Intrusion

-- The ordinary choices and interventions are classified in Exchange.data.
-- This is the permission part of the exchange argument, without a theory of will.
theorem with_enforcement {J : Standard g} (p4 : respects data J) (total : Complete (report J))
    (enf : enforceable block J) (s : Bool) :
    UPB (better data) (report J) ∧
    (∀ c, Criteria.Optional (J s) (free c)) ∧
    (∀ i, ¬ J s (invade i) ∧ Criteria.Optional (J (!s)) (stop (invade i))) ∧
    (∀ c, ¬ J (!s) (stop (free c))) ∧
    (∀ i, ¬ J s (stop (stop (invade i)))) := by
  obtain ⟨options,_,no,upb⟩ := rights p4 total enf s
  have response := (rights p4 total enf (!s)).2.1
  refine ⟨upb,?_,fun i => ⟨no i,response i⟩,?_,?_⟩
  · intro c
    refine ⟨options c,?_⟩
    cases c
    case abstain => exact ⟨free decline,options decline,by intro h; cases h⟩
    all_goals exact ⟨free abstain,options abstain,by intro h; cases h⟩
  · exact fun c yes => Bool.false_ne_true (p4 (!s) _ yes () trivial)
  · exact fun i yes => Bool.false_ne_true (p4 s _ yes () trivial)

theorem witness : eligible data good ∧ Complete (report good) ∧ enforceable block good :=
  ⟨(public_standard copying exists_plan).1, whole, good_enforces⟩
end Synthesis
end UPBPaper
