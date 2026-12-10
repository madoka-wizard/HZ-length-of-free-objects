import HZFormalization.OreDetectionDatum
import HZFormalization.FractionExteriorProjectivity
import HZFormalization.GroupAlgebraOreInversion
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Countable

/-! # The concrete exterior-square coefficients of residual detection -/

namespace HZFormalization

open ExteriorSquareProduct
open scoped nonZeroDivisors

noncomputable section

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

local notation "S" => OreTowerGroupAlgebra C
local notation "D" => C.Fraction
local notation "W" => (⋀[ℚ]^2 C.Fraction)

/-- The rational group algebra acts diagonally on the exterior square of the field. -/
@[implicit_reducible]
def oreDetectionExteriorModule : Module S W := inferInstanceAs (Module S (FractionExteriorModule C.carrier))

attribute [local instance] oreDetectionExteriorModule

theorem oreDetectionExterior_projective : Module.Projective S W :=
  fractionExteriorModule_projective C.carrier

theorem oreDetectionExterior_countable : Countable W := by
  obtain ⟨T, hT, hspan⟩ := fractionExteriorModule_countably_generated C.carrier
  letI : Countable S := (show Countable (C.carrier →₀ ℚ) from inferInstance)
  letI : Countable T := hT.to_subtype
  have h : Set.range (Subtype.val : T → W) = T := Subtype.range_coe
  have hc : Countable (Submodule.span S T) := by rw [← h]; infer_instance
  rw [hspan] at hc
  letI : Countable ↥(⊤ : Submodule S W) := hc
  let f : W → (⊤ : Submodule S W) := fun x => ⟨x, Submodule.mem_top⟩
  exact (show Function.Injective f from fun _ _ hxy => congrArg Subtype.val hxy).countable

theorem oreDetectionExterior_action : OreWedgeAction C := by
  intro b x y
  have h : MonoidAlgebra.of ℚ C.carrier b • wedge ℚ x y =
      exteriorPower.map 2 (fractionLeftRepresentation C.carrier b) (wedge ℚ x y) :=
    fractionExteriorModule_of_smul C.carrier b (wedge ℚ x y)
  rw [oreCoefficientAction_apply, h, map_wedge]
  rfl

/-- Evaluation of an exterior coefficient by the group inversion anti-automorphism. -/
def oreDetectionExteriorEvaluation : W →ₗ[ℚ] D :=
  detectionWedgeEvaluation (groupAlgebraOreInversion C.carrier)

theorem oreDetectionExteriorEvaluation_distinguished_ne_zero (b : C.carrier) (hb : b ≠ 1) :
    oreDetectionExteriorEvaluation C (wedge ℚ (C.fractionUnits b : D) 1) ≠ 0 := by
  letI := C.torsionFree
  have hb' : b⁻¹ ≠ b := (inv_ne_self (a := b)).mpr hb
  intro h
  change detectionWedgeEvaluation (groupAlgebraOreInversion C.carrier) (wedge ℚ (C.fractionUnits b : D) 1) = 0 at h
  change detectionWedgeEvaluation (groupAlgebraOreInversion C.carrier)
    (wedge ℚ (groupAlgebraOreUnit C.carrier b : D) 1) = 0 at h
  rw [detectionWedgeEvaluation_wedge, groupAlgebraOreInversion_unit, groupAlgebraOreInversion_one,
    mul_one, one_mul, sub_eq_zero] at h
  have hu : (C.fractionUnits b)⁻¹ = C.fractionUnits b := Units.ext h
  exact hb' ((groupAlgebraOreUnit_injective C.carrier) ((map_inv C.fractionUnits b).trans hu))

theorem rationalOreTowerDistinguished_ne_one (k : ℕ) : rationalOreTowerDistinguished k ≠ 1 := by
  cases k with
  | zero =>
    intro h
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd h)
  | succ k =>
    intro h
    have hz := congrArg (fun b : (rationalOreTower (k + 1)).carrier => b.left.toAdd) h
    exact one_ne_zero hz

end
end HZFormalization
