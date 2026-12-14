import Selection
set_option autoImplicit false
namespace Duties
open Universal Practical
variable {g : Arena} {I K : Type} {F : Tests g I} {J : Standard g}
  {s : g.Case} {m t : g.Question}

-- Case-local results, not based on any ruling about the other act.
-- The labels are the intended applications; the logic concerns effects.
theorem killing {loss : g.Plan s → K → Prop} (floor : Means.Floor (J s) loss)
    (erases : ∀ p, g.occurs s m p → ∀ k, loss p k) : ¬ May J s m := by
  rintro ⟨p,good,h⟩
  exact Means.last_means floor (erases p h) good

theorem taking {loss : g.Plan s → K → Prop} (finite : Means.FiniteMenu K)
    (floor : Means.Floor (J s) loss) (peer : Means.Peer (J s) loss)
    (merge : Means.Merge (J s) loss)
    (removes : ∀ p, g.occurs s t p → ∃ k, loss p k) : ¬ May J s t := by
  rintro ⟨p,good,h⟩
  obtain ⟨k,hit⟩ := removes p h
  exact Means.protect finite floor peer merge p good k hit

theorem duty (live : Live J) (ban : ¬ May J s m) :
    Criteria.Duty (J s) (fun p => ¬ g.occurs s m p) :=
  ⟨live s,fun p ok hit => ban ⟨p,ok,hit⟩⟩

-- P2 suffices to turn exclusions into strict improvement. No P1, P3,
-- P4, willability, allocation of title or separate ranking of abstention.
theorem preference (live : Live (Joint F))
    (noM : ∀ s, ¬ May (Joint F) s m) (noT : ∀ s, ¬ May (Joint F) s t) :
    Preference.PreferAbstaining (Better F) m t := by
  intro s p hit
  obtain ⟨q,good⟩ := live s
  refine ⟨q,⟨fun h => noM s ⟨q,good,h⟩,fun h => noT s ⟨q,good,h⟩⟩,best good ?_⟩
  intro ok
  exact hit.elim (fun h => noM s ⟨p,ok,h⟩) (fun h => noT s ⟨p,ok,h⟩)

-- Converse without P1 either. The moral comparison remains fixed.
theorem cost (live : Live (Joint F)) :
    Preference.PreferAbstaining (Better F) m t ↔
      (∀ s, ¬ May (Joint F) s m) ∧ (∀ s, ¬ May (Joint F) s t) := by
  refine ⟨fun pref => ⟨?_,?_⟩,fun h => preference live h.1 h.2⟩
  · rintro s ⟨p,h,act⟩
    obtain ⟨q,_,b⟩ := pref s p (.inl act)
    exact safe h q b
  · rintro s ⟨p,h,act⟩
    obtain ⟨q,_,b⟩ := pref s p (.inr act)
    exact safe h q b

-- There is a shorter direct route to the old rule-level target via the
-- standard. It uses UNIFORMITY of J in place of Exchange, not certificates.
theorem compact (live : Live (Joint F)) (uniform : Uniform (Joint F))
    (noM : ∀ s, ¬ May (Joint F) s m) (noT : ∀ s, ¬ May (Joint F) s t) :
    UPB (Better F) (RuleTest.abstain g m t) := by
  refine ⟨Joint F,live,uniform,⟨fun _ _ h => safe h,?_⟩,?_,?_⟩
  · intro s p bad
    obtain ⟨q,good⟩ := live s
    exact ⟨q,good,.one (best good bad)⟩
  · rintro _ _ ⟨_,bad⟩; cases bad
  · rintro s _ ⟨(rfl|rfl),_⟩
    · exact noM s
    · exact noT s

-- One explicit non-ownership route. The task, the finite menu, transfer
-- and combination of permitted losses, and effect coverage are visible.
-- It does not purport to ground these hypotheses in the act of debate.
theorem from_means {loss : (s : g.Case) → g.Plan s → K → Prop}
    (live : Live (Joint F)) (uniform : Uniform (Joint F))
    (finite : Means.FiniteMenu K)
    (floor : ∀ s, Means.Floor (Joint F s) (loss s))
    (peer : ∀ s, Means.Peer (Joint F s) (loss s))
    (merge : ∀ s, Means.Merge (Joint F s) (loss s))
    (endAll : ∀ s p, g.occurs s m p → ∀ k, loss s p k)
    (endOne : ∀ s p, g.occurs s t p → ∃ k, loss s p k) :
    (∀ s, Criteria.Duty (Joint F s) (fun p => ¬ g.occurs s m p)) ∧
    (∀ s, Criteria.Duty (Joint F s) (fun p => ¬ g.occurs s t p)) ∧
    Preference.PreferAbstaining (Better F) m t ∧ UPB (Better F) (RuleTest.abstain g m t) := by
  have n : ∀ s, ¬ May (Joint F) s m := fun s => killing (floor s) (endAll s)
  have d : ∀ s, ¬ May (Joint F) s t := fun s => taking finite (floor s) (peer s) (merge s) (endOne s)
  exact ⟨fun s => duty live (n s),fun s => duty live (d s),preference live n d,
    compact live uniform n d⟩
-- Same equivalence as Preference.price but without Exchange. Uniformity
-- of the grants is enough. This is a genuine weakening (witness below).
theorem reduced_price (live : Live (Joint F)) (uniform : Uniform (Joint F)) :
    UPB (Better F) (RuleTest.abstain g m t) ↔
    Preference.PreferAbstaining (Better F) m t := by
  constructor
  · intro h
    apply (cost live).mpr
    have avoid := fun u => (RuleTest.consequence m t h u).2
    constructor
    · rintro u ⟨p,ok,x⟩; exact (avoid u p (safe ok)).1 x
    · rintro u ⟨p,ok,x⟩; exact (avoid u p (safe ok)).2 x
  · intro better
    obtain ⟨xm,xt⟩ := (cost live).mp better
    exact compact live uniform xm xt

open Claims

theorem strict_reduction : Live (Joint unequal) ∧ Uniform (Joint unequal) ∧
    ¬ Exchange unequal ∧ UPB (Better unequal) (RuleTest.abstain room .flawed .fake) ∧
    Preference.PreferAbstaining (Better unequal) .flawed .fake := by
  obtain ⟨_,l,cert,u,n⟩ := separates_P1
  have bans := (certifies cert).2
  have ok := compact l u (m := Task.flawed) (t := Task.fake)
    (fun a => bans a .flawed rfl) (fun a => bans a .fake rfl)
  exact ⟨l,u,n,ok,(reduced_price l u).mp ok⟩
end Duties
