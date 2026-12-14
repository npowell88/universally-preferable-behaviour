import Enforcement
/-! The content of a demand is tested on the addressee's menu. A link
specifies the case and the exact conduct to be stopped, not just a goal. -/
set_option autoImplicit false
namespace Demand
open Direct.Universal Enforcement
variable {g : Arena} {B C : Reason g} {R : Rule g} {l : Link g}

-- A certificate uses only the comparison on the addressee's case.
-- Every instance of the contrary conduct has a decisive improvement.
def Reasons (b : Reason g) (s : g.Case) (a : g.Question) :=
  ∀ p, g.occurs s a p → ∃ q, Step b s q p

-- Extract the first step of a correction, not a change of preferences.
theorem extract {s : g.Case} {a : g.Question} (ban : Supported B s a false) :
    Reasons B s a := by
  obtain ⟨_,⟨_,_,_,gr,h⟩,n⟩ := ban
  intro p act
  obtain ⟨_,_,path⟩ := gr.2 s p (fun ok => h.2 s a n ⟨p,ok,act⟩)
  cases path with
  | one step => exact ⟨_,step⟩
  | more step _ => exact ⟨_,step⟩

-- This report has only one entry. In particular, it asserts no permissions.
def onlyBan (s : g.Case) (a : g.Question) : Rule g :=
  fun t c v => t = s ∧ c = a ∧ v = false

theorem separate (u : UPB B R) {s : g.Case} {a : g.Question} (d : Reasons B s a) :
    UPB B (onlyBan s a) := by
  obtain ⟨J,lv,un,gr,_⟩ := u
  refine ⟨J,lv,un,gr,?_,?_⟩
  · exact fun _ _ h => False.elim (Bool.false_ne_true h.2.2.symm)
  · rintro _ _ ⟨rfl,rfl,_⟩ ⟨p,ok,act⟩
    obtain ⟨q,h⟩ := d p act
    exact gr.1 _ _ ok q h

theorem criterion (u : UPB B R) (s : g.Case) (a : g.Question) :
    Supported B s a false ↔ Reasons B s a :=
  ⟨extract,fun d => ⟨onlyBan s a,separate u d,rfl,rfl,rfl⟩⟩

-- Even changing the comparison elsewhere cannot undo this result, provided
-- some standard still passes and the recipient's local comparisons agree.
theorem invariant {T : Rule g} (v : UPB C T) {s : g.Case} {a : g.Question}
    (same : ∀ p q, Step B s q p → Step C s q p) (ban : Supported B s a false) :
    UPB C (onlyBan s a) := by
  apply separate v
  intro p act
  obtain ⟨q,h⟩ := extract ban p act
  exact ⟨q,same p q h⟩

-- An enforceable DEMAND is represented separately from a permission to act.
-- E s a means 'do not do a in s' is justly enforceable. It is not defined
-- as a prohibition. Test the following readings of the subset principle:
-- compliance must be admissible, and it cannot be a mere option.
abbrev Demands (g : Arena) := g.Case → g.Question → Prop
variable {E : Demands g} {J : Standard g}

def CanComply (j : Standard g) (s : g.Case) (a : g.Question) :=
  ∃ p, j s p ∧ ¬ g.occurs s a p

def OptionalCompliance (j : Standard g) (s : g.Case) (a : g.Question) :=
  CanComply j s a ∧ May j s a

def Admissible (j : Standard g) (e : Demands g) :=
  ∀ s a, e s a → CanComply j s a

def NotOptional (j : Standard g) (e : Demands g) :=
  ∀ s a, e s a → ¬ OptionalCompliance j s a

def Scope (r : Rule g) (e : Demands g) (k : Link g) :=
  r k.intervention k.action true → e k.other k.contrary

theorem duty (possible : Admissible J E) (fixed : NotOptional J E)
    {s : g.Case} {a : g.Question} (e : E s a) :
    CanComply J s a ∧ ∀ p, J s p → ¬ g.occurs s a p :=
  ⟨possible s a e, fun p ok act => fixed s a e ⟨possible s a e,p,ok,act⟩⟩

-- The argument is about the demand itself; no permission premise occurs.
theorem independent (lv : Live J) (un : Uniform J) (gr : Grounded B J)
    (possible : Admissible J E) (fixed : NotOptional J E)
    {s : g.Case} {a : g.Question} (e : E s a) :
    Reasons B s a ∧ UPB B (onlyBan s a) := by
  have d := duty possible fixed e
  have single : UPB B (onlyBan s a) := by
    refine ⟨J,lv,un,gr,?_,?_⟩
    · exact fun _ _ h => False.elim (Bool.false_ne_true h.2.2.symm)
    · rintro _ _ ⟨rfl,rfl,_⟩ ⟨p,ok,act⟩
      exact d.2 p ok act
  exact ⟨extract ⟨_,single,rfl,rfl,rfl⟩,single⟩

-- Exactly the imported 0.5 predicate, not a new definition of Warrant.
theorem warrant (lv : Live J) (un : Uniform J) (gr : Grounded B J)
    (possible : Admissible J E) (fixed : NotOptional J E)
    (scope : Scope R E l) : Warrant B R l := by
  intro grant
  exact ⟨_,(independent lv un gr possible fixed (scope grant)).2,rfl,rfl,rfl⟩

-- Reverse the entire test for a fixed class of demands. No conclusion
-- about the source or authority of the reasons follows from this equivalence.
theorem price (lv : Live J) (un : Uniform J) (gr : Grounded B J) (e : Demands g) :
    Admissible J e ∧ NotOptional J e ↔ ∀ s a, e s a → Supported B s a false := by
  constructor
  · rintro ⟨h,n⟩ s a x
    exact ⟨_,(independent lv un gr h n x).2,rfl,rfl,rfl⟩
  · intro bans
    have avoid (s : g.Case) (a : g.Question) (x : e s a) : ¬ May J s a := by
      rintro ⟨p,ok,act⟩
      obtain ⟨q,h⟩ := extract (bans s a x) p act
      exact gr.1 s p ok q h
    constructor
    · intro s a x
      obtain ⟨p,ok⟩ := lv s
      exact ⟨p,ok,fun act => avoid s a x ⟨p,ok,act⟩⟩
    · exact fun s a x opt => avoid s a x opt.2

-- Even a single shared class for every link can be fitted after the fact.
theorem scope_price (lv : Live J) (un : Uniform J) (gr : Grounded B J)
    (r : Rule g) (links : Link g → Prop) :
    (∃ e, Admissible J e ∧ NotOptional J e ∧ ∀ k, links k → Scope r e k) ↔
    ∀ k, links k → Warrant B r k := by
  constructor
  · rintro ⟨_,h,n,c⟩ k hk
    exact warrant lv un gr h n (c k hk)
  · intro w
    let e : Demands g := fun s a => Supported B s a false
    have h := (price lv un gr e).mpr (fun _ _ x => x)
    exact ⟨e,h.1,h.2,w⟩
end Demand
