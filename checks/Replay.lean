import Audit
import SlimAudit
import Appendix
set_option autoImplicit false
namespace Slim.Replay

-- Keep the v0.2 case and policy, including all names and circumstances.
def project (s : Direct.Scene) : Facts where
  kind := match s.f.act.kind, s.f.act.parties with
    | .premeditatedKilling, _ => .premeditatedKilling
    | .sexualContact, .adultInitiatorChildRecipient => .adultChildContact
    | .sexualContact, _ => .sexualContact
    | .bodilyForce, _ => .intrusion .attack
    | .takingAnothersProperty, _ => .intrusion .take
  initiated := match s.f.act.context with | .initiated => true | _ => false
  recipient := let d := s.f.w .recipient; ⟨d.assent,d.free,d.informed,d.capable⟩

theorem sameCover (J : Direct.Universal.Standard Direct.arena) :
    Direct.Covers J ↔ Covers project J := by
  refine (Direct.Audit.cost J).trans (Iff.trans ?_ (Checks.cost project J).symm)
  have init (s : Direct.Scene) : (project s).initiated = true ↔ s.f.act.context = .initiated := by
    change (match s.f.act.context with | .initiated => true | _ => false) = true ↔ _
    cases s.f.act.context with
    | initiated => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | defense | emergency => exact ⟨(fun h => by cases h),fun h => by cases h⟩
  exact ⟨fun h s i g => h s ((init s).mp i) g,fun h s i g => h s ((init s).mpr i) g⟩

theorem translate (s : Direct.Scene) (h : Direct.targeted s.f.act) :
    (project s).initiated = true ∧ Evidence (project s).kind (project s).recipient := by
  have a := s.f.actual
  unfold project
  rcases h with h|h|h|h|h <;> rw [h] at a ⊢
  · exact ⟨rfl,a.1 rfl⟩
  · exact ⟨rfl,a.1 rfl⟩
  · exact ⟨rfl,a.2 ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,a.1 rfl⟩
  · exact ⟨rfl,a.1 rfl⟩

-- Same statement as Direct.five; no call to Direct.five.
theorem original {J : Direct.Universal.Standard Direct.arena}
    (l : Direct.Universal.Live J) (c : Direct.Covers J) :
    Direct.AllFive (fun a => ∀ s : Direct.Scene, s.f.act = a → Direct.Duty J s) := by
  apply Direct.cases_of_target
  rintro _ t s rfl
  obtain ⟨i,e⟩ := translate s t
  exact prohibitions l ((sameCover J).mp c) s i e

-- Exhaustive translations of the actual archived indices, not its moral premises.
namespace Old
abbrev C := UPBPaper.Exchange.Choice
abbrev I := UPBPaper.Exchange.Intrusion
def choice : C → Choice
  | .ownUse => .ownUse | .decline => .decline | .gift => .gift | .trade => .trade
  | .keepPromise => .keepPromise | .associate => .associate | .leave => .leave | .abstain => .abstain
def intrusion : I → Intrusion
  | .attack => .attack | .take => .take | .forcedLabor => .forcedLabor
  | .deceptiveTaking => .deceptiveTaking | .coercion => .coercion

def Applies {X : Type} (F : X → Facts) (J : X → Bool → Prop) (k : Kind) :=
  ∀ x, (F x).initiated = true → (F x).kind = k → Evidence k (F x).recipient → Duty J x

theorem expanded {X : Type} {F : X → Facts} {J : X → Bool → Prop}
    (l : Live J) (c : Covers F J) :
    (∀ i : I, Applies F J (.intrusion (intrusion i))) ∧
    (∀ a : C, Applies F J (.blockChoice (choice a))) ∧
    (∀ i : I, Applies F J (.blockDefense (intrusion i))) := by
  have all (k : Kind) : Applies F J k := by
    rintro x init rfl e
    exact prohibitions l c x init e
  exact ⟨fun _ => all _,fun _ => all _,fun _ => all _⟩
end Old
end Slim.Replay
