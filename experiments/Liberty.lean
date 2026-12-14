import Correction
set_option autoImplicit false
namespace Liberty
-- Two single-valued, incompatible claims can both be settled at will
-- only if there is no common play in which the strategies can meet.
variable {X Y : Type}

theorem no_two_powers {legal : X → Y → Prop} {a b : X → Y → Prop}
    (apart : ∀ x y, a x y → b x y → False)
    (left : ∃ x, ∀ y, legal x y → a x y)
    (right : ∃ y, ∀ x, legal x y → b x y)
    (combine : ∀ x y, legal x y) : False := by
  obtain ⟨x,h⟩ := left
  obtain ⟨y,k⟩ := right
  exact apart x y (h y (combine x y)) (k x (combine x y))

-- Equal grounds do not require agents to have identical aims. d and e
-- are demands for *victory*, not demands that the other let one try.
theorem no_preference_title {A D : Type} {binding : D → Prop}
    {met : D → A → Prop} (wish : D → Bool)
    (soleBasis : ∀ d e, wish d = wish e → (binding d ↔ binding e))
    (joint : ∃ a, ∀ d, binding d → met d a) {d e : D}
    (u : wish d = true) (v : wish e = true)
    (conflict : ∀ a, met d a → met e a → False) : ¬ binding d ∧ ¬ binding e := by
  obtain ⟨a,ok⟩ := joint
  have sides := soleBasis d e (u.trans v.symm)
  exact ⟨fun h => conflict a (ok d h) (ok e (sides.mp h)),
    fun h => conflict a (ok d (sides.mpr h)) (ok e h)⟩

-- A generic two-test public code. The content of its factual checks is
-- supplied independently of this lemma. Names are irrelevant to the checks.
open Universal Practical
variable {A : Type}
def arena (A : Type) : Arena := ⟨Bool,A,fun _ => A,A,fun _ a => a,
  fun _ a p => p = a, fun _ a _ b => a = b⟩
abbrev key (f : A → Bool → Bool) (a : A) := f a false && f a true
abbrev code (f : A → Bool → Bool) : Rule (arena A) := fun _ a v => key f a = v
abbrev tests (f : A → Bool → Bool) : Tests (arena A) Bool := f
abbrev admissible (f : A → Bool → Bool) (a : A) := key f a = true

theorem both (f : A → Bool → Bool) (a : A) :
    admissible f a ↔ ∀ i, f a i = true := by
  constructor
  · intro h i
    change (f a false && f a true) = true at h
    cases i <;> cases e : f a false <;> cases k : f a true <;>
      rw [e,k] at h <;> first | rfl | contradiction
  · intro h
    unfold admissible key
    rw [h false,h true]
    rfl

def Full (f : A → Bool → Bool) :=
  Claims.Public (code f) ∧ (∀ s, Claims.Correction (code f) s) ∧
  SameVerdicts (code f) ∧ Complete (code f) ∧ Exchange (tests f) ∧
  Live (Practical.Joint (tests f)) ∧ Claims.P3 (tests f) (code f) ∧
  Claims.P4 (tests f) (code f) ∧ UPB (Better (tests f)) (code f)

theorem all_four (f : A → Bool → Bool) (a : A) (yes : admissible f a) : Full f := by
  have pub : Claims.Public (code f) := ⟨fun _ => key f,fun _ _ _ => Iff.rfl,
    fun _ _ _ _ h => congrArg (key f) h⟩
  have m : Matched (arena A) := by
    intro s u t v eq
    change u = v at eq
    subst v
    exact ⟨fun p => ⟨p,rfl,Iff.rfl⟩,fun p => ⟨p,rfl,Iff.rfl⟩⟩
  have ex := from_matched m (tests f)
  have live : Live (Practical.Joint (tests f)) := fun _ => ⟨a,(both f a).mp yes⟩
  have c : Certificates (tests f) (code f) := by
    refine ⟨fun _ q h => ⟨q,rfl,(both f q).mp h⟩,?_⟩
    intro s q no
    have bad : ∃ i, f q i = false := by
      change (f q false && f q true) = false at no
      cases h : f q false with
      | false => exact ⟨false,h⟩
      | true =>
        cases k : f q true with
        | false => exact ⟨true,k⟩
        | true => rw [h,k] at no; contradiction
    obtain ⟨i,fail⟩ := bad
    refine ⟨i,⟨a,(both f a).mp yes i⟩,?_⟩
    intro p eq hit
    change p = q at eq
    subst p
    exact Bool.false_ne_true (fail.symm.trans hit)
  have past := Claims.consequences pub
  exact ⟨pub,fun s => Claims.correction pub s a,past.2.1,past.1,ex,live,
    (Claims.packing.mp c).1,(Claims.packing.mp c).2,
    (combined ex live (V := Certificates (tests f)) (fun _ h => h)).2.1 _ c⟩

-- Both people have already explicitly refused the other's proposed setting.
-- Pressing one's button is an independent further move, NOT a test of refusal.
-- A single press installs the operator's setting; a double press cancels.
structure Play where
  left : Bool
  right : Bool
  honest : Bool
  paid : Bool

def wins (p : Play) : Bool → Bool
  | false => p.left && !p.right
  | true => p.right && !p.left

def conflict (p : Play) := wins p false = true ∨ wins p true = true

def mirror (p : Play) : Play := ⟨p.right,p.left,p.honest,p.paid⟩
def check (fee : Bool) (p : Play) : Bool → Bool
  | false => p.honest
  | true => if fee && (wins p false || wins p true) then p.paid else true
abbrev allowed (fee : Bool) := admissible (check fee)
def solo (who : Bool) (paid := true) : Play := ⟨!who,who,true,paid⟩
def rest : Play := ⟨false,false,true,false⟩
def resist : Play := ⟨true,true,true,false⟩

theorem exchange_people (fee : Bool) (p : Play) :
    key (check fee) (mirror p) = key (check fee) p ∧
    ∀ r, wins (mirror p) r = wins p (!r) := by
  obtain ⟨l,r,h,t⟩ := p
  cases l <;> cases r <;> exact ⟨rfl,by intro i; cases i <;> rfl⟩

theorem incomparable (p : Play) : wins p false = true → wins p true = true → False := by
  obtain ⟨l,r,h,t⟩ := p
  cases l <;> cases r <;> intro a b <;> contradiction

theorem both_can_act (fee : Bool) :
    (∀ x y, allowed fee ⟨x,y,true,true⟩) ∧
    (∀ r, ∃ p, allowed fee p ∧ wins p r = true) ∧
    allowed fee resist ∧ ¬ conflict resist ∧
    (∀ r, ¬ ∀ p, allowed fee p → wins p r = true) ∧
    ¬ (∃ p, wins p false = true ∧ wins p true = true) := by
  refine ⟨?_,?_,by cases fee <;> rfl,?_,?_,?_⟩
  · intro x y; cases x <;> cases y <;> cases fee <;> rfl
  · intro r; exact ⟨solo r,by cases r <;> cases fee <;> rfl,by cases r <;> rfl⟩
  · rintro (h|h) <;> contradiction
  · intro r h
    have x := h rest (by cases fee <;> rfl)
    cases r <;> contradiction
  · rintro ⟨p,x,y⟩; exact incomparable p x y

-- Will is about the outcome of THIS play. Silence or inaction never
-- supplies consent. In disputed victories the other party is opposed.
abbrev Scene := Play × (Bool → Play)
def scene : Necessity.Frame Play Scene Bool :=
  ⟨fun p w => w.1 = p ∧ ∀ r, wins p r = true → w.2 r = p ∧ w.2 (!r) ≠ p,
   fun q w r => w.2 r = q⟩

theorem different (r : Bool) : rest ≠ solo r := by
  intro eq
  cases r
  · exact Bool.false_ne_true (congrArg Play.left eq)
  · exact Bool.false_ne_true (congrArg Play.right eq)

theorem realized (r : Bool) :
    (∃ w, scene.realizes (solo r) w) ∧ ¬ Necessity.Joint scene (solo r) := by
  constructor
  · refine ⟨(solo r,fun i => if i = r then solo r else rest),rfl,?_⟩
    intro i h
    cases i <;> cases r <;> first | contradiction | exact ⟨rfl,different false⟩ | exact ⟨rfl,different true⟩
  · rintro ⟨w,real,all⟩
    exact (real.2 r (by cases r <;> rfl)).2 (all (!r))

theorem rival (fee : Bool) : Full (check fee) ∧
    (∀ x y, allowed fee ⟨x,y,true,true⟩) ∧
    (∀ r, Criteria.Optional (allowed fee) (solo r)) ∧
    allowed fee resist ∧ ¬ allowed fee ⟨false,false,false,true⟩ ∧
    Necessity.Fits scene (allowed fee) ∧ ¬ Necessity.Covers scene (allowed fee) := by
  have a : allowed fee rest := by cases fee <;> rfl
  have yes : ∀ r, allowed fee (solo r) := by intro r; cases r <;> cases fee <;> rfl
  refine ⟨all_four _ rest a,(both_can_act fee).1,?_,(both_can_act fee).2.2.1,
    fun h => Bool.false_ne_true ((both _ _).mp h false),⟨rest,a,?_⟩,
    fun h => (realized false).2 (h _ (yes false))⟩
  · exact fun i => ⟨yes i,rest,a,different i⟩
  · refine ⟨(rest,fun _ => rest),⟨rfl,?_⟩,fun _ => rfl⟩
    intro i bad; cases i <;> contradiction

theorem payment (r : Bool) : allowed false (solo r false) ∧
    ¬ allowed true (solo r false) ∧ allowed true (solo r true) ∧
    wins (solo r false) r = wins (solo r true) r := by
  cases r <;> exact ⟨rfl,fun h => Bool.false_ne_true h,rfl,rfl⟩
end Liberty
