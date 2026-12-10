import HZFormalization.PartialCoordinateLocalization
import HZFormalization.DiagonalNumeratorFree

/-! # The diagonal module and denominator shifts -/

namespace HZFormalization

open scoped BigOperators nonZeroDivisors
open OreLocalization

noncomputable section

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000

attribute [local instance] groupPowerOreSet partialCoordinateOreSet diagonalNumeratorModule

variable (G I : Type u) [Group G] [IsSolvable G] [UniqueProds G]
  [DecidableEq I] [Nontrivial I] [OreSet (MonoidAlgebra ℚ G)⁰]

local notation "S" => MonoidAlgebra ℚ G
local notation "U" => MonoidAlgebra ℚ (I → G)
local notation "D" => GroupPowerFraction G I
local notation "K" => groupPowerPartialSubalgebra G I
local notation "N" => oreFractionNumerator U

/-- The diagonal group algebra acts on the partial-coordinate algebra by left multiplication. -/
def partialCoordinateDiagonalAlgebraMap : S →ₐ[ℚ] K :=
  (({ N with commutes' := (N).map_rat_algebraMap } : U →ₐ[ℚ] D).comp
    (groupPowerDiagonalGroupAlgebraMap G I)).codRestrict K
      (fun a => groupPowerPartialSubalgebra_numerator_mem G (groupPowerDiagonalGroupAlgebraMap G I a))

@[implicit_reducible]
def partialCoordinateDiagonalModule : Module S K :=
  Module.compHom _ (partialCoordinateDiagonalAlgebraMap G I).toRingHom

attribute [local instance] partialCoordinateDiagonalModule

theorem partialCoordinate_smul_val (a : S) (x : K) :
    ((a • x : K) : D) = N (groupPowerDiagonalGroupAlgebraMap G I a) * (x : D) := rfl

omit [DecidableEq I] [Nontrivial I] [OreSet S⁰] in
private theorem denominator_num_ne_zero (s : partialCoordinateDenominators G I) :
    N s.val ≠ 0 := by
  intro h
  exact (mem_nonZeroDivisors_iff_ne_zero.mp (partialCoordinateDenominators_le_nonZeroDivisors G I s.property))
    (oreFractionNumerator_injective (h.trans (map_zero N).symm))

private theorem denominator_inv_mem (s : partialCoordinateDenominators G I) :
    (N s.val)⁻¹ ∈ K := by
  rw [← partialCoordinateLocalization_range_eq G I]
  refine ⟨(1 : U) /ₒ s, ?_⟩
  change partialCoordinateLocalizationToFull G I ((1 : U) /ₒ s) = _
  rw [partialCoordinateLocalizationToFull_oreDiv, map_one, mul_one]

/-- Move a numerator into the partial algebra by right multiplication by the inverse denominator. -/
def partialCoordinateShift (s : partialCoordinateDenominators G I) : U →ₗ[S] K where
  toFun x := ⟨N x * (N s.val)⁻¹, (K).mul_mem (groupPowerPartialSubalgebra_numerator_mem G x)
    (denominator_inv_mem G I s)⟩
  map_add' x y := by
    apply Subtype.ext
    change N (x + y) * (N s.val)⁻¹ = N x * (N s.val)⁻¹ + N y * (N s.val)⁻¹
    rw [map_add, add_mul]
  map_smul' a x := by
    apply Subtype.ext
    change N (groupPowerDiagonalGroupAlgebraMap G I a * x) * (N s.val)⁻¹ =
      N (groupPowerDiagonalGroupAlgebraMap G I a) * (N x * (N s.val)⁻¹)
    rw [map_mul, mul_assoc]

theorem partialCoordinateShift_injective (s : partialCoordinateDenominators G I) :
    Function.Injective (partialCoordinateShift G I s) := by
  intro x y h
  apply oreFractionNumerator_injective (R := U)
  exact mul_right_cancel₀ (inv_ne_zero (denominator_num_ne_zero G I s))
    (congrArg Subtype.val h)

theorem partialCoordinateShift_mul_denominator (s : partialCoordinateDenominators G I) (x : U) :
    (partialCoordinateShift G I s x : D) * N s.val = N x := by
  change N x * (N s.val)⁻¹ * N s.val = N x
  rw [mul_assoc, inv_mul_cancel₀ (denominator_num_ne_zero G I s), mul_one]

theorem partialCoordinateShift_of_clear (s : partialCoordinateDenominators G I)
    (x : U) (y : K) (h : (y : D) * N s.val = N x) : partialCoordinateShift G I s x = y := by
  apply Subtype.ext
  apply mul_right_cancel₀ (denominator_num_ne_zero G I s)
  rw [partialCoordinateShift_mul_denominator, h]

end
end HZFormalization
