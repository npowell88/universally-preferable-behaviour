import Distinction
set_option autoImplicit false
namespace Benefit.Ride
/- One time slot. Alice has asked to ride, Bob has answered. Physical
access, not rightful title. The actual assignment is the last effective
operation on one exclusive slot. No inference from possession to title. -/
inductive Move where | leave | assignAlice | assignBob

def access (aliceStarts : Bool) (m : Move) : Bool :=
  match m with
  | .leave => aliceStarts
  | .assignAlice => true
  | .assignBob => false

-- Bob can supply access on request, refuse and stop, or actively prevent it.
-- Alice objects to being excluded. 'sayNo' and 'bar' share the same words.
inductive Reply where | supply | sayNo | bar

def answersYes : Reply → Bool
  | .supply => true
  | _ => false

def act : Reply → Move
  | .supply => .assignAlice
  | .sayNo => .leave
  | .bar => .assignBob

def receiving (start : Bool) (r : Reply) := access start (act r)
def denies (start : Bool) (r : Reply) := receiving start r = false

def action : Move → Bool
  | .leave => false
  | _ => true

def effect (start : Bool) (m : Move) (unwanted : Bool) : Trial Bool :=
  ⟨fun onOff => access start (if onOff then m else .leave),
    fun b => b = unwanted, action m⟩

def inflicted (start : Bool) (r : Reply) := Imposes (effect start (act r) false)

theorem only_bar (s : Bool) (r : Reply) : inflicted s r ↔ s = true ∧ r = .bar := by
  constructor
  · rintro ⟨done,bad,diff⟩
    cases r with
    | sayNo => exact (Bool.false_ne_true done).elim
    | supply => exact (Bool.false_ne_true (Eq.symm bad)).elim
    | bar =>
      cases s
      · exact (diff rfl).elim
      · exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,Bool.false_ne_true⟩

-- This time exclusion itself is the contested effect: failure and imposition
-- are nested on this domain, even though they are independent across domains.
theorem same_benefit (s : Bool) (r : Reply) : inflicted s r → denies s r := by
  intro h
  obtain ⟨rfl,rfl⟩ := (only_bar _ _).mp h
  rfl

theorem matched :
    answersYes .sayNo = answersYes .bar ∧
    denies false .sayNo ∧ denies true .bar ∧
    receiving false .supply = true ∧ receiving true .sayNo = true ∧
    ¬ inflicted false .sayNo ∧ inflicted true .bar :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun h => Bool.false_ne_true ((only_bar _ _).mp h).1,
    (only_bar _ _).mpr ⟨rfl,rfl⟩⟩

theorem reply_and_result_insufficient : ¬ ∃ f : Bool → Bool → Prop,
    ∀ s r, f (answersYes r) (receiving s r) ↔ inflicted s r := by
  rintro ⟨f,test⟩
  exact matched.2.2.2.2.2.1 ((test false .sayNo).mp ((test true .bar).mpr matched.2.2.2.2.2.2))

-- Now hold the entire prior history fixed: Bob has possession, Alice asks,
-- Bob says no and wants to retain it. There is no variable for resistance.
def afterNo (go : Bool) := access (receiving false .sayNo) (if go then .assignAlice else .leave)
def imposedOnBob (go : Bool) := Imposes (effect (receiving false .sayNo)
    (if go then .assignAlice else .leave) true)

theorem fixed_refusal (go : Bool) : (imposedOnBob go ↔ afterNo go = true) ∧
    (afterNo go = true ↔ go = true) := by
  cases go
  · exact ⟨⟨fun h => h.1,fun h => (Bool.false_ne_true h).elim⟩,Iff.rfl⟩
  · exact ⟨⟨fun _ => rfl,fun _ => ⟨rfl,rfl,fun e => Bool.false_ne_true e.symm⟩⟩,Iff.rfl⟩

-- Against the very same actual nonreceipt, changing the comparator from
-- 'operation omitted' to 'request granted' would label the bare no a change.
theorem comparator : receiving false .sayNo = access false .leave ∧
    receiving false .sayNo ≠ receiving false .supply ∧
    receiving true .bar ≠ access true .leave := ⟨rfl,Bool.false_ne_true,Bool.false_ne_true⟩

-- An alternative institutional rule: the spoken refusal itself triggers
-- revocation of independently continuing access. Same words, different effect.
def signal (automatic : Bool) : Trial Bool :=
  ⟨fun spoken => !(automatic && spoken),fun b => b = false,true⟩

theorem words (automatic : Bool) : Imposes (signal automatic) ↔ automatic = true := by
  cases automatic
  · exact ⟨fun h => (h.2.2 rfl).elim,fun e => (Bool.false_ne_true e).elim⟩
  · exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl,Bool.false_ne_true⟩⟩

-- A universal feasibility test for refusal vs command, not a moral rule.
-- For each person's answer there is one output: whether the joint transaction occurs.
abbrev Mechanism := Bool → Bool → Bool
def Stop (f : Mechanism) := (∀ b, f false b = false) ∧ (∀ a, f a false = false)
def Compel (f : Mechanism) := (∀ b, f true b = true) ∧ (∀ a, f a true = true)

theorem common_refusal : ∃ f : Mechanism, Stop f ∧ f true true = true :=
  ⟨fun a b => a && b,⟨fun _ => rfl,fun a => Bool.and_false a⟩,rfl⟩

theorem common_command : ∃ f : Mechanism, Compel f ∧ f false false = false :=
  ⟨fun a b => a || b,⟨fun _ => rfl,fun a => Bool.or_true a⟩,rfl⟩

theorem incompatible_powers (f : Mechanism) (no : Stop f) (yes : Compel f) : False :=
  Bool.false_ne_true ((no.2 true).symm.trans (yes.1 false))

theorem veto_price (f : Mechanism) : Stop f ↔
    ∀ a b, f a b = true → a = true ∧ b = true := by
  constructor
  · intro h a b ok
    constructor
    · cases a
      · exact (h.1 b).symm.trans ok
      · rfl
    · cases b
      · exact (h.2 a).symm.trans ok
      · rfl
  · intro h
    constructor
    · intro b; cases e : f false b
      · rfl
      · exact (h _ _ e).1.symm
    · intro a; cases e : f a false
      · rfl
      · exact (h _ _ e).2.symm
end Benefit.Ride
