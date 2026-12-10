import HZFormalization.CyclicOreField
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.LaurentSeries

/-! # The Laurent-series order of the cyclic Ore field -/

namespace HZFormalization

open scoped RatFunc nonZeroDivisors

noncomputable section

variable [OreLocalization.OreSet CyclicRationalGroupRing⁰]

/-- The standard Laurent-series embedding for the usual order on the infinite cyclic group. -/
def cyclicOreToLaurent : CyclicOreField →+* LaurentSeries ℚ :=
  (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp cyclicOreEquivRatFunc.toRingHom

theorem cyclicOreToLaurent_injective : Function.Injective cyclicOreToLaurent :=
  cyclicOreToLaurent.injective

theorem cyclicOreToLaurent_unit (n : Multiplicative ℤ) :
    cyclicOreToLaurent (groupAlgebraOreUnit (Multiplicative ℤ) n : CyclicOreField) =
      HahnSeries.single n.toAdd 1 := by
  have h := congrArg Units.val (cyclicOreEquivRatFunc_unit n)
  change cyclicOreEquivRatFunc (groupAlgebraOreUnit (Multiplicative ℤ) n : CyclicOreField) =
    (↑(rationalFunctionVariable ^ n.toAdd) : RatFunc ℚ) at h
  change (algebraMap (RatFunc ℚ) (LaurentSeries ℚ))
    (cyclicOreEquivRatFunc (groupAlgebraOreUnit (Multiplicative ℤ) n : CyclicOreField)) = _
  rw [h, Units.val_zpow_eq_zpow_val, show (rationalFunctionVariable : RatFunc ℚ) = RatFunc.X from rfl,
    map_zpow₀, show algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X =
      HahnSeries.single 1 1 from RatFunc.coe_X]
  exact (RatFunc.single_zpow (F := ℚ) n.toAdd).symm

/-- The order on the cyclic Ore field obtained from the sign of the lowest Laurent term. -/
@[implicit_reducible]
def cyclicOreLaurentOrder : LinearOrder CyclicOreField :=
  LinearOrder.lift' (fun x => toLex (cyclicOreToLaurent x))
    (toLex.injective.comp cyclicOreToLaurent_injective)

local instance : LinearOrder CyclicOreField := cyclicOreLaurentOrder

theorem cyclicOreLaurentIsStrictOrderedRing : IsStrictOrderedRing CyclicOreField :=
  Function.Injective.isStrictOrderedRing (fun x => toLex (cyclicOreToLaurent x))
    (congrArg toLex (map_zero cyclicOreToLaurent)) (congrArg toLex (map_one cyclicOreToLaurent))
    (fun x y => congrArg toLex (map_add cyclicOreToLaurent x y))
    (fun x y => congrArg toLex (map_mul cyclicOreToLaurent x y)) .rfl .rfl

theorem cyclicOre_pos_iff_leadingCoeff (x : CyclicOreField) :
    0 < x ↔ 0 < (cyclicOreToLaurent x).leadingCoeff := by
  change toLex (cyclicOreToLaurent 0) < toLex (cyclicOreToLaurent x) ↔ _
  rw [map_zero]
  exact (HahnSeries.leadingCoeff_pos_iff (x := toLex (cyclicOreToLaurent x))).symm

theorem cyclicOre_unit_pos (n : Multiplicative ℤ) :
    0 < (groupAlgebraOreUnit (Multiplicative ℤ) n : CyclicOreField) := by
  rw [cyclicOre_pos_iff_leadingCoeff, cyclicOreToLaurent_unit, HahnSeries.leadingCoeff_of_single]
  exact zero_lt_one

/-- Multiplication by any embedded group element preserves the additive order. -/
theorem cyclicOre_unit_mul_strictMono (n : Multiplicative ℤ) :
    StrictMono (fun x : CyclicOreField => (groupAlgebraOreUnit (Multiplicative ℤ) n : CyclicOreField) * x) := by
  letI := cyclicOreLaurentIsStrictOrderedRing
  intro x y h
  exact mul_lt_mul_of_pos_left h (cyclicOre_unit_pos n)

end
end HZFormalization
