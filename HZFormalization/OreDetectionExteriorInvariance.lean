import HZFormalization.OreDetectionExterior
import HZFormalization.DetectionStepThree

/-! # Invariance of the wedge detector on the concrete module -/

namespace HZFormalization

open ExteriorSquareProduct
open scoped nonZeroDivisors

noncomputable section

attribute [local instance] OreTowerStage.oreSet oreDetectionExteriorModule

variable (C : OreTowerStage.{0})

local notation "W" => (⋀[ℚ]^2 C.Fraction)
local notation "β" => oreCoefficientAction C W

theorem oreDetectionExteriorEvaluation_smul (b : C.carrier) (w : W) :
    oreDetectionExteriorEvaluation C (MonoidAlgebra.of ℚ C.carrier b • w) =
      oreDetectionExteriorEvaluation C w := by
  let e := detectionCoefficientAction β b
  have he : e.toLinearMap = detectionWedgeAction (C.fractionUnits b) := by
    apply linearMap_ext_on_wedge
    intro x y
    change actionAdd β b (wedge ℚ x y) = detectionWedgeAction (C.fractionUnits b) (wedge ℚ x y)
    rw [oreDetectionExterior_action C b x y, detectionWedgeAction, map_wedge]
    rfl
  have h : (oreDetectionExteriorEvaluation C).comp e.toLinearMap = oreDetectionExteriorEvaluation C := by
    rw [he]
    exact detectionWedgeEvaluation_comp_action (groupAlgebraOreInversion C.carrier)
      (groupAlgebraOreInversion_mul C.carrier) (groupAlgebraOreUnit C.carrier b)
      (groupAlgebraOreInversion_unit C.carrier b)
  exact LinearMap.congr_fun h w

end
end HZFormalization
