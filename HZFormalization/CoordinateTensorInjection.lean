import HZFormalization.CoordinateFractionTensor
import HZFormalization.OreCommonDenominator

/-! # Injectivity of the tensor-coordinate map by clearing left denominators -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors
open OreLocalization

noncomputable section

set_option maxHeartbeats 400000

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G] [OreSet (MonoidAlgebra ℚ G)⁰]

attribute [local instance] groupPowerOreSet

local notation "S" => MonoidAlgebra ℚ G
local notation "D" => GroupAlgebraOreDivisionRing G
local notation "T" d => (⨂[ℚ] _ : Fin d, D)

private def fractionTensorDiagonal (d : ℕ) : D →* T d :=
  (PiTensorProduct.tprodMonoidHom ℚ).comp
    { toFun := fun a _ => a, map_one' := rfl, map_mul' _ _ := rfl }

private def fractionTensorDenominator (d : ℕ) : S →* T d :=
  (fractionTensorDiagonal G d).comp (rationalOreNumeratorAlgHom G).toMonoidHom

omit [IsSolvable G] in
private theorem coordinateTensor_clear (d : ℕ) (x : T d) :
    ∃ s : S⁰, ∃ z : ⨂[ℚ] _ : Fin d, S,
      fractionTensorDenominator G d (s : S) * x = coordinateNumeratorTensorMap G d z := by
  classical
  let Q := fractionTensorDenominator G d
  let N := coordinateNumeratorTensorMap G d
  change ∃ s : S⁰, ∃ z, Q (s : S) * x = N z
  induction x using PiTensorProduct.induction_on with
  | smul_tprod q x =>
    obtain ⟨s, hs⟩ := exists_common_left_ore_denominator_family (R := S) (ι := Fin d) (fun i => x i)
    choose r hr using hs
    refine ⟨s, q • PiTensorProduct.tprod ℚ r, ?_⟩
    change PiTensorProduct.tprod ℚ (fun _ : Fin d => oreFractionNumerator S (s : S)) *
      (q • PiTensorProduct.tprod ℚ x) = N _
    rw [PiTensorProduct.mul_def, map_smul, PiTensorProduct.mul_tprod_tprod, map_smul N]
    change q • PiTensorProduct.tprod ℚ _ = q • coordinateNumeratorTensorMap G d (PiTensorProduct.tprod ℚ r)
    rw [coordinateNumeratorTensorMap_tprod]
    exact congrArg (q • ·) (congrArg (PiTensorProduct.tprod ℚ) (funext hr))
  | add x y hx hy =>
    obtain ⟨s, a, ha⟩ := hx
    obtain ⟨t, b, hb⟩ := hy
    let u := oreDenom (s : S) t
    let v := oreNum (s : S) t
    have hst : (u : S) * (s : S) = v * (t : S) := ore_eq (s : S) t
    have step (r s : S) (w : T d) (z : ⨂[ℚ] _ : Fin d, S) (h : Q s * w = N z) :
        Q (r * s) * w = N (PiTensorProduct.tprod ℚ (fun _ : Fin d => r) * z) := by
      rw [map_mul Q, mul_assoc, h, map_mul N]
      change _ = coordinateNumeratorTensorMap G d (PiTensorProduct.tprod ℚ (fun _ : Fin d => r)) * _
      rw [coordinateNumeratorTensorMap_tprod]
      rfl
    refine ⟨u * s, PiTensorProduct.tprod ℚ (fun _ : Fin d => (u : S)) * a +
      PiTensorProduct.tprod ℚ (fun _ : Fin d => v) * b, ?_⟩
    change Q ((u : S) * (s : S)) * (x + y) = N _
    rw [mul_add, map_add N, step (u : S) (s : S) x a ha, hst, step v (t : S) y b hb]

/-- The separate-coordinate multiplication map on the tensor power of a stage's
fraction division ring is injective. -/
theorem coordinateFractionTensor_injective (d : ℕ) : Function.Injective (coordinateFractionTensor G d) := by
  apply (injective_iff_map_eq_zero (coordinateFractionTensor G d)).mpr
  intro x hx
  obtain ⟨s, z, hz⟩ := coordinateTensor_clear G d x
  have hzero := congrArg (coordinateFractionTensor G d) hz
  rw [map_mul, hx, mul_zero, coordinateFractionTensor_numerator] at hzero
  have hz0 : z = 0 := by
    apply (coordinateNumeratorTensorEquiv G d).injective
    apply oreFractionNumerator_injective (R := MonoidAlgebra ℚ (Fin d → G))
    rw [map_zero, map_zero]
    exact hzero.symm
  rw [hz0, map_zero] at hz
  have hs : oreFractionNumerator S (s : S) ≠ 0 := fun h =>
    nonZeroDivisors.coe_ne_zero s (oreFractionNumerator_injective (h.trans (map_zero _).symm))
  have hu : IsUnit (fractionTensorDenominator G d (s : S)) :=
    (isUnit_iff_ne_zero.mpr hs).map (fractionTensorDiagonal G d)
  exact hu.mul_left_cancel (hz.trans (mul_zero _).symm)

end
end HZFormalization
