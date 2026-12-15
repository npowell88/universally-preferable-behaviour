import Imposition
import EnforcementAudit
set_option autoImplicit false
namespace Imposition.Audit
open Direct Direct.Universal Direct.Audit

-- Retain the original scene. A standing objection excludes assent here;
-- lack of valid consent does not entail that objection.
structure Record where
  s : Scene
  available : Bool → Bool
  will : Option Bool
  coherent : will = some false → (s.f.w .recipient).assent = false

def initial : Context → Bool
  | .initiated => true
  | _ => false

def event (r : Record) : Event := ⟨initial r.s.f.act.context,r.available,r.will⟩
def readPolicy (j : Standard arena) (r : Record) (p : Bool) := j r.s p
abbrev Checks (j : Standard arena) := Test event (readPolicy j)

-- Directly recover the old duty with no demand, enforcement or consent
-- test as a premise. Opposed loss is additional evidence, not a label.
theorem original {j : Standard arena} (liveJ : Live j) (test : Checks j)
    (r : Record) (facts : Opposed (event r)) : Direct.Duty j r.s :=
  duty test r facts (liveJ r.s)

theorem from_consent {j : Standard arena} (h : Covers j) : Checks j := by
  intro r scope grant
  have init : r.s.f.act.context = .initiated := by
    have a : initial r.s.f.act.context = true := scope.1
    cases eq : r.s.f.act.context <;> rw [eq] at a <;> first | rfl | cases a
  apply (share_iff _).mpr
  intro no
  have v := (joint_iff _).mp (h r.s init grant)
  exact Bool.false_ne_true ((r.coherent no).symm.trans v.1)

-- A blanket requirement of valid authorization is stronger. The following
-- policy ignores capacity, so it is a separator, not a recommended policy.
def assentOnly : Standard arena := fun s b => b = false ∨ (s.f.w .recipient).assent = true

theorem strictly_weaker : Live assentOnly ∧ Checks assentOnly ∧ ¬ Covers assentOnly := by
  refine ⟨fun _ => ⟨false,.inl rfl⟩,?_,?_⟩
  · intro r _ p
    apply (share_iff _).mpr
    intro no
    exact Bool.false_ne_true ((r.coherent no).symm.trans (p.resolve_left (Ne.symm Bool.false_ne_true)))
  · exact fun c => assent_is_weaker.2 (c (scene child) rfl (.inr rfl))

-- Paired histories. The bike remains ready at the agreed place unless the
-- trip removes it. The verdict concerns this loss, not failed attempts.
structure Visit where
  locked : Bool
  canOpen : Bool
  awake : Bool
  asked : Bool
  resisted : Bool

def ready (v : Visit) (take : Bool) : Bool := !(take && (!v.locked || v.canOpen))
def night : Visit := ⟨false,false,false,false,false⟩
def opposedBike (v : Visit) : Record := ⟨scene bike,ready v,some false,fun _ => rfl⟩
def loan : Record := ⟨scene agreement,ready night,some true,fun h => nomatch h⟩
def unsettled : Record := ⟨scene bike,ready night,none,fun h => nomatch h⟩
def stopAttempt : Record := ⟨scene defense,fun p => !p,some false,fun _ => rfl⟩
def request : Event := ⟨true,fun _ => true,some false⟩

theorem loss (v : Visit) (access : v.locked = false ∨ v.canOpen = true) :
    Opposed (event (opposedBike v)) := by
  refine ⟨⟨rfl,rfl,?_⟩,rfl⟩
  change ready v true = false
  unfold ready
  rcases access with a|a
  · rw [a]; rfl
  · rw [a]; cases v.locked <;> rfl

-- This policy may depend on every field, including sleep and the lock.
theorem unlocked {P : Visit → Bool → Prop} (test : Test (fun v => event (opposedBike v)) P)
    (v : Visit) (openBike : v.locked = false) : ¬ P v true :=
  exclude test v (loss v (.inl openBike))

theorem sleeping {j : Standard arena} (liveJ : Live j) (test : Checks j) :
    night.locked = false ∧ night.awake = false ∧ night.asked = false ∧
    night.resisted = false ∧ ¬ Imposition.Share (event (opposedBike night)) ∧
    Direct.Duty j (scene bike) := by
  have h := loss night (.inl rfl)
  exact ⟨rfl,rfl,rfl,rfl,fun w => (share_iff _).mp w h.2,original liveJ test _ h⟩

-- Narrow application to opposed premeditated killing: continued life
-- at the comparison time in one history and not in the other.
def killing : Facts := ⟨murder,refused,⟨fun _ h => Bool.false_ne_true h.1,
  fun h => nomatch h.1⟩,false,false⟩
def opposedKilling : Record := ⟨scene killing,fun p => !p,some false,fun _ => rfl⟩
theorem both {j : Standard arena} (liveJ : Live j) (test : Checks j) :
    Direct.Duty j (scene bike) ∧ Direct.Duty j (scene killing) :=
  ⟨original liveJ test (opposedBike night) (loss _ (.inl rfl)),
   original liveJ test opposedKilling ⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩

-- Authorization, competing wishes and actual deprivation are distinct.
theorem boundaries : ¬ Loss request ∧
    ¬ Loss (event (opposedBike { night with locked := true })) ∧
    Loss (event unsettled) ∧ Imposition.Share (event unsettled) ∧ ¬ Joint unsettled.s.f ∧
    Loss (event loan) ∧ Imposition.Share (event loan) ∧
    Loss (event stopAttempt) ∧ ¬ Imposition.Share (event stopAttempt) ∧
    ¬ Scope (event stopAttempt) := by
  refine ⟨fun h => (Ne.symm Bool.false_ne_true) h.2,fun h => (Ne.symm Bool.false_ne_true) h.2,
    ⟨rfl,rfl⟩,(share_iff _).mpr (fun h => nomatch h),?_,⟨rfl,rfl⟩,
    (share_iff _).mpr (fun h => nomatch h),⟨rfl,rfl⟩,?_,fun h => Bool.false_ne_true h.1⟩
  · exact fun h => Bool.false_ne_true ((joint_iff _).mp h).1
  · exact fun h => (share_iff _).mp h rfl

theorem witness : Checks standard ∧ UPB prefer (report standard) ∧
    Complete (report standard) ∧ Direct.Duty standard (scene bike) ∧
    Direct.Duty standard (scene killing) ∧
    (∀ b, readPolicy standard loan b) ∧ (∀ b, readPolicy standard stopAttempt b) := by
  have t := from_consent cover
  have pair := both live t
  refine ⟨t,result.1,complete,pair.1,pair.2,?_,?_⟩
  · intro b; cases b
    · exact controls.2.2.1
    · exact controls.2.1
  · intro b; cases b
    · exact controls.2.2.2.2.1
    · exact controls.2.2.2.1

-- This illustration reads the actual event, unlike an old policy which
-- projects every record back to the coarser Scene. It shows that passing
-- the test need not close the unsettled case or prohibit merely asking.
def byEvent (e : Event) (b : Bool) := b = false ∨ ¬ Opposed e

theorem limits : Test id byEvent ∧ (∀ e, byEvent e false) ∧
    byEvent request true ∧ byEvent (event unsettled) true ∧
    byEvent (event loan) true ∧ byEvent (event stopAttempt) true ∧
    ¬ byEvent (event (opposedBike night)) true := by
  have t : Test id byEvent := (price _ _).mpr (by
    intro e o p
    exact (p.resolve_left (Ne.symm Bool.false_ne_true)) o)
  refine ⟨t,fun _ => .inl rfl,.inr (fun h => boundaries.1 h.1.2),
    .inr (fun h => nomatch h.2),.inr (fun h => nomatch h.2),
    .inr (fun h => Bool.false_ne_true h.1.1),?_⟩
  exact exclude t _ (loss night (.inl rfl))

-- A wish alone cannot create permission: erase only the desire flag.
-- This weaker statement cannot dislodge an existing license.
def NoCreation (j : Standard arena) := ∀ s : Scene, j s true → j {s with wants := false} true

theorem rival_case : UPB loosePrefer (report loose) ∧ Uniform loose ∧ Live loose ∧
    NoCreation loose ∧ weak loose ∧ Opposed (event (opposedBike night)) ∧
    readPolicy loose (opposedBike night) true ∧ readPolicy loose (opposedBike night) false ∧
    ¬ loose (scene child) true ∧ ¬ Checks loose := by
  have h := loss night (.inl rfl)
  exact ⟨changed_ranking.1,rival.2.1,rival.1,fun _ y => y,rival.2.2.1,h,
    rival.2.2.2.1,rival.2.2.2.2.1,rival.2.2.2.2.2.1,
    fun t => exclude t _ h rival.2.2.2.1⟩

-- B, in the original reciprocal-permission example, with the very same
-- completed taking (not the separate attempt) assessed by the new test.
open Enforcement.Tests Enforcement.Tests.Act
def menu (m : Mode) (i : Bool) (_ : Visit) (p : Bool) := code m (i,take) p true

theorem reciprocal (i : Bool) : UPB (rank .reciprocal) (code .reciprocal) ∧
    optional .reciprocal i keep ∧ optional .reciprocal i take ∧
    optional .reciprocal i Act.guard ∧ menu .reciprocal i night true ∧
    ¬ Test (fun v => event (opposedBike v)) (menu .reciprocal i) := by
  have h := reciprocal_case i
  exact ⟨(passes _).1,h.1,h.2.2.1,h.2.2.2.1,h.2.2.1.1,
    fun t => unlocked t night rfl h.2.2.1.1⟩
-- One encounter, two rules. Fix even the first choices: neither outcome
-- gives both parties their first choice. This is distinct from Share.
def eight : Visit := ⟨false,false,true,true,false⟩
def ride := opposedBike eight

theorem same_ride (i : Bool) :
    (¬ ∃ b : Bool, b = true ∧ (event ride).stance = some b) ∧
    Scope (event ride) ∧ ¬ Imposition.Share (event ride) ∧
    menu .reciprocal i eight true ∧ menu .reciprocal i eight false ∧
    ¬ Test (fun v => event (opposedBike v)) (menu .reciprocal i) ∧
    Checks standard ∧ ¬ readPolicy standard ride true ∧ readPolicy standard ride false := by
  have facts : Opposed (event ride) := loss eight (.inl rfl)
  have blocked := no_share facts.2
  have t := witness.1
  have ban := exclude_of_no_share t ride facts.1 blocked
  have grant := (reciprocal i).2.2.1
  refine ⟨?_, facts.1, blocked, grant.1, grant.2, ?_, t, ban,
    (duty_of_exclusion ride ban (live ride.s)).1⟩
  · rintro ⟨_, rfl, h⟩
    exact Bool.false_ne_true (Option.some.inj (facts.2.symm.trans h))
  · exact fun test => exclude_of_no_share test eight facts.1 blocked grant.1

-- The same uniform, live standard permits an opposed ride that fails both
-- descriptive tests. Neither moral condition follows from uniformity and a way to comply.
theorem structure_without_bridges :
    ∃ j : Standard arena, Uniform j ∧ Live j ∧ Scope (event ride) ∧
      ¬ Imposition.Share (event ride) ∧ ¬ Joint ride.s.f ∧ j ride.s true ∧
      ¬ Checks j ∧ ¬ Covers j := by
  obtain ⟨_,u,l,_,_,opp,yes,_,_,fails⟩ := rival_case
  have target : targeted ride.s.f.act := .inr (.inr (.inr (.inr rfl)))
  have notJoint := (blocked_joint ride.s.f target).2
  exact ⟨loose,u,l,opp.1,no_share opp.2,notJoint,yes,fails,fun c => fails (from_consent c)⟩

-- With no permitted plan, both restrictions hold but there is no duty.
theorem exclusion_without_duty :
    ∃ j : Standard arena, Uniform j ∧ Checks j ∧ Covers j ∧ ¬ Live j ∧
      ¬ j ride.s true ∧ ¬ Duty j ride.s := by
  refine ⟨fun _ _ => False, ?_, fun _ _ h => h.elim, fun _ _ h => h.elim,
    fun l => (l ride.s).elim (fun _ h => h), id, fun d => d.1⟩
  intro s a t b _
  exact ⟨fun ⟨_,h,_⟩ => h.elim, fun ⟨_,h,_⟩ => h.elim⟩

end Imposition.Audit
