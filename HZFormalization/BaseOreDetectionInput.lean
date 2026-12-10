import HZFormalization.BaseRationalDetection
import HZFormalization.CyclicTowerSuccessor
import HZFormalization.OreDetectionInput
import HZFormalization.IteratedResidualLocality

/-! # The base detection witnesses in the actual Ore tower -/

namespace HZFormalization

open scoped Ordinal nonZeroDivisors

noncomputable section

attribute [local instance] OreTowerStage.oreSet

local notation "C₀" => (rationalOreTower 0)
local notation "e" => rationalOreTowerBaseEquivRatFunc

private theorem baseOreUnitToRatFunc (b : Multiplicative ℤ) :
    e ((C₀).fractionUnits b : (C₀).Fraction) = (rationalFunctionShiftUnits b : RatFunc ℚ) :=
  congrArg Units.val (rationalOreTowerBaseEquivRatFunc_unit b)

/-- Identify the rational-function model of the base witnesses with the first Ore successor. -/
def baseRationalToOreDetection : BaseRationalGroup →* (C₀).successor.carrier :=
  SemidirectProduct.map (e).symm.toAddEquiv.toMultiplicative (MonoidHom.id _) (by
    intro b
    apply MonoidHom.ext
    intro x
    apply Multiplicative.toAdd.injective
    apply (e).injective
    change e ((e).symm ((rationalFunctionShiftUnits b : RatFunc ℚ) * x.toAdd)) =
      e (((C₀).fractionUnits b : (C₀).Fraction) * (e).symm x.toAdd)
    rw [(e).apply_symm_apply, map_mul, (e).apply_symm_apply, baseOreUnitToRatFunc])

theorem baseRationalToOreDetection_variable :
    (e).symm (RatFunc.X : RatFunc ℚ) = ((C₀).fractionUnits (rationalOreTowerDistinguished 0) : (C₀).Fraction) := by
  apply (e).injective
  rw [(e).apply_symm_apply, baseOreUnitToRatFunc]
  change (RatFunc.X : RatFunc ℚ) = ↑(rationalFunctionVariable ^ (1 : ℤ))
  rw [zpow_one]
  rfl

end
end HZFormalization
