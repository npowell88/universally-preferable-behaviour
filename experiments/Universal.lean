/- Lean 4.12.0, no imports. A rule-level reconstruction, not a definition of
   moral truth. The predicate Valid, the comparison, and the rule are separate.
   All plans are feasible joint plans, not individual wish lists. -/
set_option autoImplicit false
namespace Universal

structure Arena where
  Case : Type
  Question : Type
  Plan : Case → Type
  Fact : Type
  facts : (s : Case) → Plan s → Fact
  occurs : (s : Case) → Question → Plan s → Prop
  like : Case → Question → Case → Question → Prop

-- true: an explicit permission. false: an explicit prohibition. Silence
-- is neither; a raw rule can even assert both. A duty bans its omission.
abbrev Rule (g : Arena) := g.Case → g.Question → Bool → Prop
abbrev Standard (g : Arena) := (s : g.Case) → g.Plan s → Prop
abbrev Reason (g : Arena) := g.Fact → g.Fact → Prop
variable {g : Arena}

def May (J : Standard g) (s : g.Case) (a : g.Question) :=
  ∃ p, J s p ∧ g.occurs s a p

def Honors (J : Standard g) (R : Rule g) :=
  (∀ s a, R s a true → May J s a) ∧ (∀ s a, R s a false → ¬ May J s a)

def Uniform (J : Standard g) :=
  ∀ s a t b, g.like s a t b → (May J s a ↔ May J t b)

def Live (J : Standard g) := ∀ s, ∃ p, J s p

-- A necessary structural test with no normative comparison in its definition.
def Structural (R : Rule g) := ∃ J, Live J ∧ Uniform J ∧ Honors J R

-- B x y means there is a decisive objective reason for x rather than y.
-- Only descriptive facts are available to B. Which facts count, and whether
-- B really is such a reason relation, require independent justification.
def Step (B : Reason g) (s : g.Case) (x y : g.Plan s) :=
  B (g.facts s x) (g.facts s y)

def Stable (B : Reason g) : Standard g := fun s p => ∀ q, ¬ Step B s q p

-- Nonempty path of decisive improvements starting at the second plan.
inductive Improves {P : Type} (b : P → P → Prop) : P → P → Prop where
  | one {x y} : b x y → Improves b x y
  | more {x y z} : b y z → Improves b x y → Improves b x z

-- Our normative target: a live, uniform public standard. Accepted plans
-- are undefeated; every rejected plan has a finite correction to an accepted
-- plan. The target itself makes NO reference to Valid or LocalSupport.
def Grounded (B : Reason g) (J : Standard g) :=
  (∀ s p, J s p → Stable B s p) ∧
  (∀ s p, ¬ J s p → ∃ q, J s q ∧ Improves (Step B s) q p)

def UPB (B : Reason g) (R : Rule g) :=
  ∃ J, Live J ∧ Uniform J ∧ Grounded B J ∧ Honors J R

def Together (B : Reason g) (Valid : Rule g → Prop) :=
  ∃ J, Live J ∧ Uniform J ∧ Grounded B J ∧ ∀ R, Valid R → Honors J R

-- INPUTS. No quantification over a public standard, answers of other
-- people, universal verdicts, or a common compliant plan in LocalSupport.
-- Each grant has some undefeated exercise. Every way of violating a ban
-- faces a decisive counterproposal; it may itself violate this or another ban.
def LocalSupport (B : Reason g) (R : Rule g) :=
  (∀ s a, R s a true → ∃ p, g.occurs s a p ∧ Stable B s p) ∧
  (∀ s a, R s a false → ∀ p, g.occurs s a p → ∃ q, Step B s q p)

-- A descriptive check, independent of B, Valid and the verdicts. A name
-- swap must not change which relevant facts and act instances are possible.
def Copy (g : Arena) (s : g.Case) (a : g.Question) (t : g.Case) (b : g.Question) :=
  ∀ p, ∃ q, g.facts s p = g.facts t q ∧ (g.occurs s a p ↔ g.occurs t b q)

def Matched (g : Arena) := ∀ s a t b, g.like s a t b →
  Copy g s a t b ∧ Copy g t b s a

def Options (g : Arena) := ∀ s, Nonempty (g.Plan s)
def Terminates (B : Reason g) := ∀ s, WellFounded (Step B s)
-- Explicit case split for a constructive proof. Classical logic also supplies it.
def Checkable (B : Reason g) := ∀ s p, Stable B s p ∨ ∃ q, Step B s q p

variable {B : Reason g} {R : Rule g} {J : Standard g}

theorem transport {s t : g.Case} {a b : g.Question} (forth : Copy g s a t b)
    (back : Copy g t b s a) (yes : May (Stable B) s a) : May (Stable B) t b := by
  obtain ⟨x, undefeated, occurs⟩ := yes
  obtain ⟨y, same, event⟩ := forth x
  refine ⟨y, ?_, event.mp occurs⟩
  intro z better
  obtain ⟨w, eq, _⟩ := back z
  apply undefeated w
  unfold Step at *
  rw [← eq, same]
  exact better

-- Even without termination, local support rules out exceptional verdicts.
theorem same_answers (m : Matched g) (B : Reason g) : Uniform (Stable B) := by
  intro s a t b h
  obtain ⟨f, r⟩ := m s a t b h
  exact ⟨transport f r, transport r f⟩

theorem answers (l : LocalSupport B R) : Honors (Stable B) R := by
  constructor
  · intro s a grant
    obtain ⟨p, occ, ok⟩ := l.1 s a grant
    exact ⟨p, ok, occ⟩
  · rintro s a ban ⟨p, ok, occ⟩
    obtain ⟨q, better⟩ := l.2 s a ban p occ
    exact ok q better

theorem no_special_pleading {S : Rule g} (m : Matched g)
    (r : LocalSupport B R) (u : LocalSupport B S)
    {s t : g.Case} {a b : g.Question} (same : g.like s a t b)
    (allow : R s a true) (ban : S t b false) : False :=
  (answers u).2 t b ban ((same_answers m B s a t b same).mp ((answers r).1 s a allow))

-- A partial rule can be silent. For a complete rule, derive equality of
-- the rule's OWN verdicts, not just a compatible uniform extension.
def Complete (R : Rule g) := ∀ s a, R s a true ∨ R s a false
def SameVerdicts (R : Rule g) :=
  ∀ s a t b, g.like s a t b → ∀ v, R s a v ↔ R t b v

theorem complete_uniform {R : Rule g} (full : Complete R)
    (u : Uniform J) (h : Honors J R) : SameVerdicts R := by
  intro s a t b like v
  have eq := u s a t b like
  have first : R s a true → ¬ R t b false :=
    fun yes no => h.2 t b no (eq.mp (h.1 s a yes))
  have second : R t b true → ¬ R s a false :=
    fun yes no => h.2 s a no (eq.mpr (h.1 t b yes))
  cases v with
  | true => exact ⟨fun yes => (full t b).resolve_right (first yes),
                   fun yes => (full s a).resolve_right (second yes)⟩
  | false => exact ⟨fun no => (full t b).resolve_left (fun yes => second yes no),
                    fun no => (full s a).resolve_left (fun yes => first yes no)⟩

-- In particular, the universality component needs no termination, checkability
-- or common-plan existence premise. There is no subjective will parameter.
theorem universal_verdicts (m : Matched g) (l : LocalSupport B R)
    (full : Complete R) : SameVerdicts R :=
  complete_uniform full (same_answers m B) (answers l)

-- For a specific act, only the grant on ONE side and the exclusion of
-- ALL its instances on the other do work. They are genuine distinct inputs.
theorem opposed_reasons {s t : g.Case} {a b : g.Question}
    (pair : Copy g s a t b ∧ Copy g t b s a)
    (grant : ∃ p, g.occurs s a p ∧ Stable B s p)
    (ban : ∀ p, g.occurs t b p → ∃ q, Step B t q p) : False := by
  obtain ⟨p, occ, ok⟩ := grant
  obtain ⟨y, good, act⟩ := transport (B := B) pair.1 pair.2 ⟨p, ok, occ⟩
  obtain ⟨z, wins⟩ := ban y act
  exact good z wins

-- The step from one objection at a time to an actual terminal joint plan.
theorem settle (wf : Terminates B) (test : Checkable B) (s : g.Case) (p : g.Plan s) :
    Stable B s p ∨ ∃ q, Stable B s q ∧ Improves (Step B s) q p := by
  induction p using (wf s).induction with
  | h p ih =>
    rcases test s p with ok | ⟨q, step⟩
    · exact Or.inl ok
    · right
      rcases ih q step with last | ⟨z, last, path⟩
      · exact ⟨q, last, .one step⟩
      · exact ⟨z, last, .more step path⟩

theorem common_standard (m : Matched g) (opts : Options g)
    (wf : Terminates B) (test : Checkable B) (Valid : Rule g → Prop)
    (sound : ∀ r, Valid r → LocalSupport B r) : Together B Valid := by
  refine ⟨Stable B, ?_, same_answers m B, ⟨fun _ _ h => h, ?_⟩,
    fun r v => answers (sound r v)⟩
  · intro s
    obtain ⟨x⟩ := opts s
    rcases settle wf test s x with ok | ⟨y, ok, _⟩
    · exact ⟨x, ok⟩
    · exact ⟨y, ok⟩
  · intro s x bad
    exact (settle wf test s x).resolve_left bad

theorem individual {Valid : Rule g → Prop} (h : Together B Valid)
    (v : Valid R) : UPB B R := by
  obtain ⟨j, live, uni, obj, respects⟩ := h
  exact ⟨j, live, uni, obj, respects R v⟩

-- Main result. Valid is an arbitrary, external predicate, not defined as UPB.
theorem all_valid_rules (m : Matched g) (opts : Options g)
    (wf : Terminates B) (test : Checkable B) (Valid : Rule g → Prop)
    (sound : ∀ r, Valid r → LocalSupport B r) : ∀ r, Valid r → UPB B r :=
  fun _ v => individual (common_standard m opts wf test Valid sound) v

theorem split_classically (B : Reason g) : Checkable B := by
  intro s p
  exact (Classical.em (∃ q, Step B s q p)).imp_left id |>.symm.imp_left
    (fun h q k => h ⟨q, k⟩)

theorem all_valid_rules_classical (m : Matched g) (opts : Options g)
    (wf : Terminates B) (Valid : Rule g → Prop)
    (sound : ∀ r, Valid r → LocalSupport B r) : ∀ r, Valid r → UPB B r :=
  all_valid_rules m opts wf (split_classically B) Valid sound

theorem structural (h : UPB B R) : Structural R := by
  obtain ⟨j, live, uni, _, respects⟩ := h
  exact ⟨j, live, uni, respects⟩

-- Concrete corollaries. Only bans are obligations; grants are not commands.
def Obeys (Valid : Rule g → Prop) (s : g.Case) (p : g.Plan s) :=
  ∀ r, Valid r → ∀ a, r s a false → ¬ g.occurs s a p

theorem compliant {Valid : Rule g → Prop} (h : ∀ r, Valid r → Honors J r)
    {s : g.Case} {p : g.Plan s} (ok : J s p) : Obeys Valid s p :=
  fun r v a ban occ => (h r v).2 s a ban ⟨p, ok, occ⟩

theorem joint_duties {Valid : Rule g → Prop} (h : Together B Valid) (s : g.Case) :
    ∃ p, Obeys Valid s p := by
  obtain ⟨_, live, _, _, good⟩ := h
  obtain ⟨p, ok⟩ := live s
  exact ⟨p, compliant good ok⟩

theorem exercise {Valid : Rule g → Prop} (h : Together B Valid)
    (v : Valid R) {s : g.Case} {a : g.Question} (may : R s a true) :
    ∃ p, Obeys Valid s p ∧ g.occurs s a p := by
  obtain ⟨_, _, _, _, good⟩ := h
  obtain ⟨p, ok, act⟩ := (good R v).1 s a may
  exact ⟨p, compliant good ok, act⟩

theorem correction {Valid : Rule g → Prop} (h : Together B Valid)
    (v : Valid R) {s : g.Case} {a : g.Question} (ban : R s a false)
    {p : g.Plan s} (act : g.occurs s a p) :
    ∃ q, Obeys Valid s q ∧ ¬ g.occurs s a q ∧ Improves (Step B s) q p := by
  obtain ⟨_, _, _, obj, good⟩ := h
  obtain ⟨q, ok, path⟩ := obj.2 s p (fun k => (good R v).2 s a ban ⟨p, k, act⟩)
  have all := compliant good ok
  exact ⟨q, all, all R v a ban, path⟩

-- Reverse audit. For the SAME reason relation and the SAME rule, UPB
-- entails the local evidence. This is a characterization, not free morality.
theorem local_cost (h : UPB B R) : LocalSupport B R := by
  obtain ⟨_, _, _, obj, good⟩ := h
  constructor
  · intro s a grant
    obtain ⟨p, ok, act⟩ := good.1 s a grant
    exact ⟨p, act, obj.1 s p ok⟩
  · intro s a ban p act
    obtain ⟨_, _, path⟩ := obj.2 s p (fun k => good.2 s a ban ⟨p, k, act⟩)
    cases path with
    | one better => exact ⟨_, better⟩
    | more better _ => exact ⟨_, better⟩

theorem exact_cost (m : Matched g) (opts : Options g) (wf : Terminates B)
    (test : Checkable B) (Valid : Rule g → Prop) :
    (∀ r, Valid r → LocalSupport B r) ↔ (∀ r, Valid r → UPB B r) :=
  ⟨all_valid_rules m opts wf test Valid, fun h r v => local_cost (h r v)⟩

end Universal
