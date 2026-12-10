import HZFormalization.BilinearSemidirectExtension
import HZFormalization.Algebra.ExteriorSquareProduct
import Mathlib.Algebra.Module.LinearMap.Rat

/-! # The surface defect in the detection extension -/

namespace HZFormalization

noncomputable section

open ExteriorSquareProduct

variable {V M B : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℚ M] [Group B]

/-- The half-wedge cocycle in equation (6.10), as an integral bilinear map. -/
def detectionHalfPairing (j : (⋀[ℚ]^2 V) →ₗ[ℚ] M) : V →ₗ[ℤ] V →ₗ[ℤ] M :=
  (((1 / 2 : ℚ) • (wedge ℚ).compr₂ j)).restrictScalars₁₂ ℤ ℤ

@[simp] theorem detectionHalfPairing_apply (j : (⋀[ℚ]^2 V) →ₗ[ℚ] M) (x y : V) :
    detectionHalfPairing j x y = (1 / 2 : ℚ) • j (wedge ℚ x y) := rfl

theorem detectionHalfPairing_sub_swap (j : (⋀[ℚ]^2 V) →ₗ[ℚ] M) (x y : V) :
    detectionHalfPairing j x y - detectionHalfPairing j y x = j (wedge ℚ x y) := by
  rw [detectionHalfPairing_apply, detectionHalfPairing_apply, wedge_swap ℚ x y, map_neg,
    smul_neg, sub_neg_eq_add, ← add_smul]
  norm_num

variable (α : B →* MulAut (Multiplicative V)) (β : B →* MulAut (Multiplicative M))
variable (j : (⋀[ℚ]^2 V) →ₗ[ℚ] M)

/-- Equivariance of the wedge coefficients gives equivariance of the half-wedge cocycle. -/
theorem detectionHalfPairing_equivariant
    (hj : ∀ b x y, actionAdd β b (j (wedge ℚ x y)) = j (wedge ℚ (actionAdd α b x) (actionAdd α b y))) :
    BilinearCocycleEquivariant α β (detectionHalfPairing j) := by
  intro b x y
  rw [detectionHalfPairing_apply, detectionHalfPairing_apply, ← hj]
  let f : M →+ M :=
    { toFun := actionAdd β b
      map_zero' := actionAdd_zero β b
      map_add' := actionAdd_add β b }
  exact map_rat_smul f _ _

variable (hc : BilinearCocycleEquivariant α β (detectionHalfPairing j))

/-- The extension in equation (6.10), constructed as a semidirect product. -/
abbrev DetectionExtension :=
  BilinearSemidirectExtension α β (detectionHalfPairing j) hc

local notation "proj" => bilinearSemidirectProjection α β (detectionHalfPairing j) hc
local notation "incl" => bilinearSemidirectKernel α β (detectionHalfPairing j) hc

/-- Equation (6.11) before passing to the first coefficient quotient. -/
theorem detection_surface_defect_coefficient
    (r p s h : DetectionExtension α β j hc) (u v : V) (b : B)
    (hr : proj r = ⟨Multiplicative.ofAdd u, 1⟩)
    (hp : proj p = ⟨Multiplicative.ofAdd v, 1⟩)
    (hs : proj s = 1) (hh : (proj h).right = b) :
    (inverseFirstCommutator r p * inverseFirstCommutator s h).left.central =
      j (wedge ℚ u v) + (actionAdd β b⁻¹ s.left.central - s.left.central) := by
  have hr₁ : r = SemidirectProduct.inl r.left := SemidirectProduct.ext rfl
    (congrArg (fun g : Multiplicative V ⋊[α] B => g.right) hr)
  have hp₁ : p = SemidirectProduct.inl p.left := SemidirectProduct.ext rfl
    (congrArg (fun g : Multiplicative V ⋊[α] B => g.right) hp)
  have hs₁ := (bilinearSemidirectProjection_eq_one_iff α β (detectionHalfPairing j) hc s).mp hs
  have hr₀ : r.left.base.toAdd = u := congrArg (fun g : Multiplicative V ⋊[α] B => g.left.toAdd) hr
  have hp₀ : p.left.base.toAdd = v := congrArg (fun g : Multiplicative V ⋊[α] B => g.left.toAdd) hp
  conv_lhs => rw [hr₁, hp₁, hs₁]
  rw [bilinearSemidirect_surface_defect]
  change detectionHalfPairing j r.left.base.toAdd p.left.base.toAdd -
      detectionHalfPairing j p.left.base.toAdd r.left.base.toAdd +
        (actionAdd β h.right⁻¹ s.left.central - s.left.central) = _
  rw [detectionHalfPairing_sub_swap, hr₀, hp₀, show h.right = b from hh]

/-- The surface-defect coefficient and the prescribed wedge have the same image modulo
any submodule containing the coefficient action difference. -/
theorem detection_surface_defect_mod
    (r p s h : DetectionExtension α β j hc) (u v : V) (b : B)
    (hr : proj r = ⟨Multiplicative.ofAdd u, 1⟩)
    (hp : proj p = ⟨Multiplicative.ofAdd v, 1⟩)
    (hs : proj s = 1) (hh : (proj h).right = b)
    (P : Submodule ℚ M) (hP : ∀ m, actionAdd β b⁻¹ m - m ∈ P) :
    P.mkQ (inverseFirstCommutator r p * inverseFirstCommutator s h).left.central =
      P.mkQ (j (wedge ℚ u v)) := by
  rw [detection_surface_defect_coefficient α β j hc r p s h u v b hr hp hs hh, map_add]
  have hz : P.mkQ (actionAdd β b⁻¹ s.left.central - s.left.central) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hP _
  rw [hz, add_zero]

end
end HZFormalization
