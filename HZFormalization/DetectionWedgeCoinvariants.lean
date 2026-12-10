import HZFormalization.Algebra.ExteriorSquareLift
import Mathlib.Algebra.Algebra.Bilinear

/-! # An invariant alternating pairing on the detection exterior square -/

namespace HZFormalization

noncomputable section

open ExteriorSquareProduct

variable {D : Type*} [DivisionRing D] [Algebra ℚ D]

private def skewPairing (ι : D →ₗ[ℚ] D) : D →ₗ[ℚ] D →ₗ[ℚ] D :=
  let b := (LinearMap.mul ℚ D).compl₁₂ ι LinearMap.id
  b - b.flip

/-- The alternating map sending a wedge to the difference of the two products
after applying the division-ring anti-automorphism in the first coordinate. -/
def detectionWedgeEvaluation (ι : D →ₗ[ℚ] D) : (⋀[ℚ]^2 D) →ₗ[ℚ] D :=
  ExteriorSquareProduct.lift (skewPairing ι) (fun x => by
    change ι x * x - ι x * x = 0
    exact sub_self _)

@[simp] theorem detectionWedgeEvaluation_wedge (ι : D →ₗ[ℚ] D) (x y : D) :
    detectionWedgeEvaluation ι (wedge ℚ x y) = ι x * y - ι y * x := by
  rw [detectionWedgeEvaluation, lift_wedge]
  rfl

/-- The diagonal action of a division-ring unit on its exterior square over the rationals. -/
def detectionWedgeAction (g : Dˣ) : (⋀[ℚ]^2 D) →ₗ[ℚ] (⋀[ℚ]^2 D) :=
  exteriorPower.map 2 (Units.mulLeftLinearEquiv ℚ D g).toLinearMap

/-- The coinvariant relations for the specified subset of units. -/
def detectionWedgeRelations (S : Set Dˣ) : Submodule ℚ (⋀[ℚ]^2 D) :=
  ⨆ g : S, LinearMap.range (detectionWedgeAction g.1 - LinearMap.id)

theorem detectionWedgeEvaluation_comp_action (ι : D →ₗ[ℚ] D)
    (hanti : ∀ x y, ι (x * y) = ι y * ι x)
    (g : Dˣ) (hg : ι (g : D) = ↑g⁻¹) :
    (detectionWedgeEvaluation ι).comp (detectionWedgeAction g) = detectionWedgeEvaluation ι := by
  have h (x y : D) : ι ((g : D) * x) * ((g : D) * y) = ι x * y := by
    rw [hanti, hg, mul_assoc, ← mul_assoc (↑g⁻¹ : D), Units.inv_mul, one_mul]
  apply linearMap_ext_on_wedge
  intro x y
  rw [LinearMap.comp_apply, detectionWedgeAction, map_wedge, detectionWedgeEvaluation_wedge,
    detectionWedgeEvaluation_wedge]
  exact congrArg₂ Sub.sub (h x y) (h y x)

theorem detectionWedgeRelations_le_ker (ι : D →ₗ[ℚ] D)
    (hanti : ∀ x y, ι (x * y) = ι y * ι x)
    (S : Set Dˣ) (hS : ∀ g ∈ S, ι (g : D) = ↑g⁻¹) :
    detectionWedgeRelations S ≤ (detectionWedgeEvaluation ι).ker := by
  apply iSup_le
  rintro ⟨g, hg⟩ _ ⟨w, rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (detectionWedgeEvaluation_comp_action ι hanti g (hS g hg)) w)

/-- The detecting wedge has a nonzero class in the coinvariants whenever the
inversion map sends the detecting unit to its distinct inverse. -/
theorem detection_wedge_not_mem_relations (ι : D →ₗ[ℚ] D)
    (hanti : ∀ x y, ι (x * y) = ι y * ι x) (hone : ι 1 = 1)
    (S : Set Dˣ) (hS : ∀ g ∈ S, ι (g : D) = ↑g⁻¹)
    (g : Dˣ) (hg : ι (g : D) = ↑g⁻¹) (hne : (↑g⁻¹ : D) ≠ (g : D)) :
    wedge ℚ (g : D) 1 ∉ detectionWedgeRelations S := by
  intro h
  have he := LinearMap.mem_ker.mp (detectionWedgeRelations_le_ker ι hanti S hS h)
  rw [detectionWedgeEvaluation_wedge, hg, hone, mul_one, one_mul, sub_eq_zero] at he
  exact hne he

end
end HZFormalization
