import UPBPaper
set_option autoImplicit false
open UPBPaper
#check UPBPaper.one
#print axioms UPBPaper.one
#check UPBPaper.five
#print axioms UPBPaper.five
#check UPBPaper.permission
#print axioms UPBPaper.permission
#check UPBPaper.upb
#print axioms UPBPaper.upb
#check UPBPaper.verdicts
#print axioms UPBPaper.verdicts

namespace Audit
-- Examples and independence checks; none is imported by the paper.
def denied : World
  | .initiator => ⟨true,true,true,true⟩
  | .recipient => ⟨false,true,true,true⟩
def bike : Facts := ⟨theft,denied,⟨fun _ h => Bool.false_ne_true h.1,
  fun h => nomatch h.1⟩,true,false⟩
def transfer : Facts := ⟨{theft with recipientFact := .open},fun _ => ⟨true,true,true,true⟩,
  ⟨(fun h => nomatch h),fun h => nomatch h.1⟩,false,false⟩
def defense : Facts := ⟨{assault with context := .defense},denied,
  ⟨fun _ h => Bool.false_ne_true h.1,fun h => nomatch h.1⟩,false,true⟩
def scene (f : Facts) : Scene := ⟨f,⟨.alice,.bob,fun h => nomatch h⟩,false,true,false⟩
def narrow (f : Facts) : Bool := match f.act.context with
  | .defense => f.stopsCurrentAttack
  | _ => false
theorem noException : A10 narrow := by
  intro f t
  unfold ground narrow
  rcases t with h|h|h|h|h <;> rw [h] <;> exact Bool.false_ne_true

theorem controls : A6 Basis ∧ A10 narrow ∧ code narrow (scene bike) true false ∧
    code narrow (scene transfer) true true ∧ code narrow (scene defense) true true ∧
    code narrow (scene defense) false true :=
  ⟨fun _ y _ n => y.resolve_left n, noException,
   verdicts noException _ (.inr (.inr (.inr (.inr rfl)))),
   (permission _ _).mpr (.inl ⟨rfl,rfl,rfl,rfl⟩), (permission _ _).mpr (.inr rfl),
   ⟨false, fun _ h => False.elim (Bool.false_ne_true h.1),rfl⟩⟩

-- Each half can fail independently for the arbitrary-policy theorem.
def bodilyOnly (i : Intervention) := BodilyInterference i → Basis i
theorem dropA6 : A10 narrow ∧ ¬ A6 bodilyOnly ∧ possible narrow bodilyOnly theft := by
  have y : bodilyOnly (event narrow bike) := fun h => False.elim (h.elim id id)
  exact ⟨noException,fun h => (five h noException).2 ⟨bike,rfl,y⟩,⟨bike,rfl,y⟩⟩

def economy (f : Facts) := match f.act.context with
  | .initiated => f.savesResources
  | _ => narrow f
theorem dropA10 : A6 Basis ∧ ¬ A10 economy ∧ possible economy Basis theft ∧
    Universal.UPB (comparison economy) (code economy) ∧ code economy (scene bike) true true :=
  ⟨controls.1, fun n => n bike (.inr (.inr (.inr (.inr rfl)))) rfl,
    ⟨bike,rfl,.inr rfl⟩,(upb economy).2,(permission _ _).mpr (.inr rfl)⟩

-- All five descriptions have witnesses, including apparent assent without capacity.
theorem realized : AllFive (fun a => ∃ f : Facts, f.act = a) := by
  refine ⟨⟨⟨⟨murder,denied,?_,false,false⟩,rfl⟩, ⟨⟨rape,denied,?_,false,false⟩,rfl⟩,
    ⟨⟨childSexualAbuse,fun _ => ⟨true,true,true,false⟩,?_,false,false⟩,rfl⟩,
    ⟨⟨assault,denied,?_,false,false⟩,rfl⟩⟩,⟨bike,rfl⟩⟩
  · exact ⟨fun _ h => Bool.false_ne_true h.1,fun h => nomatch h.1⟩
  · exact ⟨fun _ h => Bool.false_ne_true h.1,fun h => nomatch h.2⟩
  · exact ⟨(fun h => nomatch h), fun _ => rfl⟩
  · exact ⟨fun _ h => Bool.false_ne_true h.1,fun h => nomatch h.1⟩
end Audit
#check Audit.controls
#print axioms Audit.controls
#check Audit.dropA6
#print axioms Audit.dropA6
#check Audit.dropA10
#print axioms Audit.dropA10
#check Audit.realized
#print axioms Audit.realized
