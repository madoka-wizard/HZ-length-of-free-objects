import HZFormalization.ModuleFiltrationCoordinateComplete
import HZFormalization.InsertionExponentialAction
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Completeness of the insertion module for its grading filtration -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule

variable (C : OreTowerStage.{0}) (V : Type*) [AddCommGroup V] [Module ℚ V]

local instance (n : ℕ) : Algebra ℚ (InsertionFraction C n) := inferInstance

local instance (n : ℕ) : Module ℚ (InsertionFraction C n) :=
  (inferInstance : Algebra ℚ (InsertionFraction C n)).toModule

theorem insertionSuccessorFiltration_antitone :
    Antitone (insertionSuccessorFiltration C V) :=
  fun _ _ hij _ hx n hn => hx n (hn.trans_le hij)

@[simp] theorem insertionSuccessorFiltration_zero :
    insertionSuccessorFiltration C V 0 = ⊤ := by
  ext x
  exact ⟨fun _ => Submodule.mem_top, fun _ n hn => (Nat.not_lt_zero n hn).elim⟩

/-- A compatible family of truncations uniquely determines each coefficient of the insertion module. -/
theorem insertionFiltrationLimitUnit_bijective :
    Function.Bijective (moduleFiltrationLimitUnit (R := MonoidAlgebra ℚ C.successor.carrier)
      (M := InsertionModule C V) (insertionSuccessorFiltration C V)
      (insertionSuccessorFiltration_antitone C V)) := by
  letI (n : ℕ) : AddCommGroup (InsertionGrade C V n) :=
    TensorProduct.addCommGroup (R := ℚ) (M := (symmetricInsertionFraction C n : Type)) (N := V)
  exact moduleFiltrationLimitUnit_bijective_of_coordinates
    (V := fun n => InsertionGrade C V n) (AddEquiv.refl _)
    (insertionSuccessorFiltration C V) (insertionSuccessorFiltration_antitone C V) (fun _ _ => Iff.rfl)

end
end HZFormalization
