import Duties
/- An explicit positive model and a rival differing on ONE policy choice.
   At a deadline the respondent can dispatch an answer by either of two
   interchangeable bikes. The task requires personal dispatch. A third
   item is unrelated to it. Title and opposition are case data. -/
set_option autoImplicit false
namespace Workshop
open Universal Practical
inductive Move where
  | rest | kill | takeA | takeB | takeBoth | takeSpare
  | giveSpare | defend | recover | falsify
open Move

-- Left and right columns ask whether dispatch by A or B is still possible.
def remains : Move → Bool → Bool
  | kill | takeBoth => fun _ => false
  | takeA => fun i => i
  | takeB => fun i => !i
  | _ => fun _ => true

def loss (p : Move) (k : Bool) := remains p k = false
-- The broad policy requires a way to deliver. The strict policy keeps both.
def check (strict : Bool) (p : Move) : Bool → Bool
  | false => match p with | falsify => false | _ => true
  | true => if strict then remains p false && remains p true
            else remains p false || remains p true
abbrev P (strict : Bool) := Liberty.admissible (check strict)
abbrev F (strict : Bool) := Liberty.tests (check strict)
abbrev world := Liberty.arena Move
abbrev taskTake (p : Move) := p = takeA ∨ p = takeB ∨ p = takeBoth
def anyTheft (p : Move) := taskTake p ∨ p = takeSpare
def opposed (p : Move) := anyTheft p ∨ p = kill ∨ p = defend ∨ p = recover
-- Defense and recovery here describe instances with actual opposition
-- BUILT INTO THE DESCRIPTION, not everyone's view of the general right.
abbrev Scene := Move × (Bool → Move)
def frame : Necessity.Frame Move Scene Bool :=
  ⟨fun p w => w.1 = p ∧ w.2 false = p ∧ (opposed p → w.2 true ≠ p),
   fun p w r => w.2 r = p⟩

theorem actual (p : Move) : ∃ w, frame.realizes p w := by
  refine ⟨(p,fun r => if r then rest else p),rfl,rfl,?_⟩
  change opposed p → rest ≠ p
  intro opp e
  subst p
  rcases opp with (((h|h|h)|h)|h|h|h) <;> cases h

theorem willing (p : Move) : Necessity.Joint frame p ↔ ¬ opposed p := by
  constructor
  · rintro ⟨w,real,all⟩ conflict
    exact real.2.2 conflict (all true)
  · intro h
    exact ⟨(p,fun _ => p),⟨rfl,rfl,fun x => False.elim (h x)⟩,fun _ => rfl⟩

theorem two_policies (d : Bool) : Liberty.Full (check d) ∧
    (∀ s p, Joint (F d) s p ↔ P d p) ∧
    Means.Floor (P d) loss ∧ Means.Peer (P d) loss := by
  have room : Means.Floor (P d) loss := by
    intro p ok
    cases d <;> cases p <;> first
      | exact ⟨false,fun h => Bool.false_ne_true h.symm⟩
      | exact ⟨true,fun h => Bool.false_ne_true h.symm⟩ | exact False.elim (Bool.false_ne_true ok)
  refine ⟨Liberty.all_four _ rest (by cases d <;> rfl),fun _ p => (Liberty.both _ p).symm,room,?_⟩
  rintro i j ⟨p,yes,hit⟩
  cases d
  · cases j
    · exact ⟨takeA,rfl,rfl⟩
    · exact ⟨takeB,rfl,rfl⟩
  · cases p <;> cases i <;> first
      | exact False.elim (Bool.false_ne_true yes)
      | exact False.elim (Bool.false_ne_true hit.symm)

theorem retains (s : world.Case) : Means.Safe (Joint (F true) s) loss := by
  intro p yes i hit
  have good := (Liberty.both (check true) p).mpr yes
  cases p <;> cases i <;> first | exact Bool.false_ne_true good | exact Bool.false_ne_true hit.symm

-- Explicitly check non-vacuity of the premises of the conditional proof.
-- This example does not infer protection from an assertion; the strict
-- test already requires keeping both routes. The reverse audit is visible.
theorem application :
    (∀ s, Criteria.Duty (Joint (F true) s) (fun p => ¬ world.occurs s kill p)) ∧
    (∀ s, Criteria.Duty (Joint (F true) s) (fun p => ¬ world.occurs s takeA p)) ∧
    Preference.PreferAbstaining (Better (F true)) kill takeA ∧
    UPB (Better (F true)) (RuleTest.abstain world kill takeA) := by
  have complete := (two_policies true).1
  have ex := complete.2.2.2.2.1
  have live := complete.2.2.2.2.2.1
  have all := fun s => (Means.price false Means.two).mpr (retains s)
  apply Duties.from_means (loss := fun _ => loss) live (universal ex) Means.two
    (fun s => (all s).1) (fun s => (all s).2.1) (fun s => (all s).2.2)
  · intro s p h k; change p = kill at h; subst p; rfl
  · intro s p h; change p = takeA at h; subst p; exact ⟨false,rfl⟩

theorem quota_rival : P false takeA ∧ P false takeB ∧ ¬ P false takeBoth ∧
    ¬ P false kill ∧ ¬ Means.Merge (P false) loss ∧
    Criteria.Optional (P false) takeA ∧ ¬ Necessity.Joint frame takeA ∧
    ¬ Preference.PreferAbstaining (Better (F false)) kill takeA ∧
    ¬ UPB (Better (F false)) (RuleTest.abstain world kill takeA) := by
  obtain ⟨full,_,floor,peer⟩ := two_policies false
  have live := full.2.2.2.2.2.1
  have uniform := universal full.2.2.2.2.1
  have no : ¬ Preference.PreferAbstaining (Better (F false)) kill takeA :=
    fun pr => ((Duties.cost live).mp pr).2 false ⟨takeA,(Liberty.both _ _).mp rfl,rfl⟩
  exact ⟨rfl,rfl,fun h => Bool.false_ne_true h,fun h => Bool.false_ne_true h,
    fun m => Means.protect Means.two floor peer m takeA rfl false rfl,
    ⟨rfl,rest,rfl,fun h => Move.noConfusion h⟩,
    fun j => (willing _).mp j (.inl (.inl (.inl rfl))),no,
    fun u => no ((Duties.reduced_price live uniform).mp u)⟩

theorem exclusions : (¬ P true kill) ∧ (∀ p, taskTake p → ¬ P true p) ∧
    ¬ Criteria.Optional (P true) kill ∧ ¬ Criteria.Optional (P true) takeA := by
  have k : ¬ P true kill := fun h => Bool.false_ne_true h
  have t : ∀ p, taskTake p → ¬ P true p := by
    rintro _ (rfl|rfl|rfl) h <;> exact Bool.false_ne_true h
  exact ⟨k,t,(Selection.no_middle k).2,(Selection.no_middle (t takeA (.inl rfl))).2⟩

def domain (p : Move) := p = rest ∨ p = giveSpare ∨ p = kill ∨ taskTake p

theorem scoped_contrast : Necessity.Covers frame (fun p => P true p ∧ domain p) ∧
    Necessity.Fits frame (P true) ∧ ¬ Necessity.Covers frame (P true) ∧
    Necessity.Joint frame giveSpare ∧ Criteria.Optional (P true) giveSpare ∧
    Criteria.Optional (P true) defend ∧ Criteria.Optional (P true) recover ∧
    P true takeSpare ∧ anyTheft takeSpare ∧ ¬ P true falsify := by
  have yes : Necessity.Joint frame rest := by
    apply (willing _).mpr; rintro (((h|h|h)|h)|h|h|h) <;> cases h
  have gift : Necessity.Joint frame giveSpare := by
    apply (willing _).mpr; rintro (((h|h|h)|h)|h|h|h) <;> cases h
  refine ⟨?_,⟨rest,rfl,yes⟩,?_,gift,⟨rfl,rest,rfl,fun h => Move.noConfusion h⟩,
    ⟨rfl,rest,rfl,fun h => Move.noConfusion h⟩,⟨rfl,rest,rfl,fun h => Move.noConfusion h⟩,
    rfl,.inr rfl,fun h => Bool.false_ne_true h⟩
  · rintro p ⟨ok,(rfl|rfl|rfl|hit)⟩
    · exact yes
    · exact gift
    · exact False.elim (exclusions.1 ok)
    · exact False.elim (exclusions.2.1 p hit ok)
  · exact fun cover => (willing defend).mp (cover defend rfl) (.inr (.inr (.inl rfl)))

-- Same transfer of an unneeded item with and without permission of the
-- holder. The two task tests literally cannot tell the descriptions apart.
theorem blind_spot (d : Bool) (i : Bool) :
    check d takeSpare i = check d giveSpare i ∧
    (P d takeSpare ↔ P d giveSpare) ∧
    ¬ Necessity.Joint frame takeSpare ∧ Necessity.Joint frame giveSpare :=
  ⟨rfl,Iff.rfl,fun joint => (willing _).mp joint (.inl (.inr rfl)),
    scoped_contrast.2.2.2.1⟩
end Workshop
