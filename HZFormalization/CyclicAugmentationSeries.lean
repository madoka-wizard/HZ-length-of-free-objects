import HZFormalization.Algebra.LaurentSeries
import HZFormalization.Algebra.GroupRingAugmentation
import HZFormalization.CyclicOreField
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # The cyclic group algebra inside rational power series -/

namespace HZFormalization

noncomputable section

/-- The unit used to embed the Laurent polynomial variable as one plus
the augmentation parameter of the cyclic base. -/
def cyclicAugmentationSeriesUnit : (PowerSeries ℚ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit (PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ)))).unit

@[simp] theorem cyclicAugmentationSeriesUnit_val :
    (cyclicAugmentationSeriesUnit : PowerSeries ℚ) = 1 + PowerSeries.X :=
  IsUnit.unit_spec _

/-- Evaluation of the cyclic group algebra at one plus the power-series parameter. -/
def cyclicAugmentationSeriesEvaluation : CyclicRationalGroupRing →+* PowerSeries ℚ :=
  (LaurentSeries.eval cyclicAugmentationSeriesUnit).toRingHom.comp cyclicGroupRingToLaurent.toRingHom

theorem cyclicAugmentationSeriesEvaluation_injective :
    Function.Injective cyclicAugmentationSeriesEvaluation :=
  (LaurentSeries.eval_injective cyclicAugmentationSeriesUnit cyclicAugmentationSeriesUnit_val).comp
    cyclicGroupRingToLaurent.injective

@[simp] theorem cyclicAugmentationSeriesEvaluation_of (g : Multiplicative ℤ) :
    cyclicAugmentationSeriesEvaluation (MonoidAlgebra.of ℚ (Multiplicative ℤ) g) =
      (↑(cyclicAugmentationSeriesUnit ^ g.toAdd) : PowerSeries ℚ) := by
  change LaurentSeries.eval cyclicAugmentationSeriesUnit (cyclicGroupRingToLaurent
    (MonoidAlgebra.of ℚ (Multiplicative ℤ) g)) = _
  rw [cyclicGroupRingToLaurent_of, LaurentSeries.eval_T]

/-- The generator minus one maps to the power-series parameter. -/
theorem cyclicAugmentationSeriesEvaluation_generator_sub_one :
    cyclicAugmentationSeriesEvaluation
      (MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd 1) - 1) = PowerSeries.X := by
  rw [map_sub, map_one cyclicAugmentationSeriesEvaluation, cyclicAugmentationSeriesEvaluation_of]
  change (↑(cyclicAugmentationSeriesUnit ^ (1 : ℤ)) : PowerSeries ℚ) - 1 = _
  rw [zpow_one, cyclicAugmentationSeriesUnit_val, add_sub_cancel_left]

/-- Every group monomial has constant coefficient one in the augmentation
parameter. -/
theorem cyclicAugmentationSeriesEvaluation_constantCoeff_of (g : Multiplicative ℤ) :
    PowerSeries.constantCoeff (cyclicAugmentationSeriesEvaluation
      (MonoidAlgebra.of ℚ (Multiplicative ℤ) g)) = 1 := by
  rw [cyclicAugmentationSeriesEvaluation_of]
  have h : Units.map (PowerSeries.constantCoeff (R := ℚ)).toMonoidHom cyclicAugmentationSeriesUnit = 1 := by
    apply Units.ext
    change PowerSeries.constantCoeff (cyclicAugmentationSeriesUnit : PowerSeries ℚ) = 1
    rw [cyclicAugmentationSeriesUnit_val]
    simp
  change ((Units.map (PowerSeries.constantCoeff (R := ℚ)).toMonoidHom
    (cyclicAugmentationSeriesUnit ^ g.toAdd)) : ℚ) = 1
  rw [map_zpow, h, one_zpow, Units.val_one]

/-- The constant term of the evaluation is the cyclic augmentation. -/
theorem cyclicAugmentationSeriesEvaluation_constantCoeff (a : CyclicRationalGroupRing) :
    PowerSeries.constantCoeff (cyclicAugmentationSeriesEvaluation a) =
      groupRingAugmentation ℚ (Multiplicative ℤ) a := by
  let f := (PowerSeries.constantCoeff (R := ℚ)).comp cyclicAugmentationSeriesEvaluation
  let f' : CyclicRationalGroupRing →ₐ[ℚ] ℚ := { f with commutes' := f.map_rat_algebraMap }
  have h : f' = groupRingAugmentation ℚ (Multiplicative ℤ) := by
    apply MonoidAlgebra.algHom_ext
    intro g
    change PowerSeries.constantCoeff (cyclicAugmentationSeriesEvaluation
      (MonoidAlgebra.of ℚ (Multiplicative ℤ) g)) = groupRingAugmentation ℚ (Multiplicative ℤ)
        (MonoidAlgebra.of ℚ (Multiplicative ℤ) g)
    rw [cyclicAugmentationSeriesEvaluation_constantCoeff_of, groupRingAugmentation_of]
  exact DFunLike.congr_fun h a

end

end HZFormalization
