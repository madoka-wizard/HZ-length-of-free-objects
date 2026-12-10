import HZFormalization.Algebra.ExteriorSquare
import HZFormalization.Algebra.ExteriorSquareProduct
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Algebra.Module.Projective

/-! # The exterior square as a summand of a diagonal tensor square -/

namespace HZFormalization

open scoped MonoidAlgebra TensorProduct
open ExteriorSquareProduct Representation

noncomputable section

section Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V)

/-- The exterior-square representation of a linear representation. -/
def exteriorSquareRepresentation : Representation k G (⋀[k]^2 V) where
  toFun g := exteriorPower.map 2 (ρ g)
  map_one' := by
    rw [map_one]
    exact exteriorPower.map_id
  map_mul' g h := by
    rw [map_mul]
    exact exteriorPower.map_comp (ρ h) (ρ g)

/-- The canonical wedge quotient of the diagonal tensor representation. -/
def tensorSquareToExterior : IntertwiningMap (ρ.tprod ρ) (exteriorSquareRepresentation ρ) := by
  let f := TensorProduct.lift (wedge (V := V) k)
  apply f.intertwiningMap_of_isIntertwiningMap
  intro g z
  have h : f.comp (TensorProduct.map (ρ g) (ρ g)) =
      (exteriorPower.map 2 (ρ g)).comp f := by
    apply TensorProduct.ext'
    intro x y
    simp only [f, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul, map_wedge]
  exact LinearMap.congr_fun h z

end Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V)

private theorem antisym_apply_wedge (x y : V) :
    ExteriorSquare.antisym (wedge k x y) = x ⊗ₜ[k] y - y ⊗ₜ[k] x := by
  rw [wedge_apply, ExteriorSquare.antisym_apply_ιMulti]
  rfl

/-- Antisymmetrization intertwines the exterior-square and diagonal tensor-square actions. -/
def exteriorSquareToTensor : IntertwiningMap (exteriorSquareRepresentation ρ) (ρ.tprod ρ) :=
  ExteriorSquare.antisym.intertwiningMap_of_isIntertwiningMap _ _
    (fun g z => ExteriorSquare.antisym_map (ρ g) z)

private theorem tensorSquareToExterior_comp_antisym :
    (tensorSquareToExterior ρ).toLinearMap.comp (exteriorSquareToTensor ρ).toLinearMap =
      (2 : k) • (LinearMap.id : (⋀[k]^2 V) →ₗ[k] ⋀[k]^2 V) := by
  apply linearMap_ext_on_wedge
  intro x y
  change TensorProduct.lift (wedge k) (ExteriorSquare.antisym (wedge k x y)) = (2 : k) • wedge k x y
  rw [antisym_apply_wedge, map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, wedge_swap k x y,
    sub_neg_eq_add, two_smul]

/-- In characteristic zero, projectivity of the diagonal tensor square
implies projectivity of the exterior square over the group algebra. -/
theorem exteriorSquareRepresentation_projective_of_tensor [CharZero k]
    [Module.Projective k[G] (ρ.tprod ρ).asModule] :
    Module.Projective k[G] (exteriorSquareRepresentation ρ).asModule := by
  let ι := IntertwiningMap.equivLinearMapAsModule _ _ (exteriorSquareToTensor ρ)
  let r := IntertwiningMap.equivLinearMapAsModule _ _ ((2 : k)⁻¹ • tensorSquareToExterior ρ)
  apply Module.Projective.of_split ι r
  apply LinearMap.ext
  intro z
  change (2 : k)⁻¹ • ((tensorSquareToExterior ρ).toLinearMap.comp
      (exteriorSquareToTensor ρ).toLinearMap) z = z
  rw [tensorSquareToExterior_comp_antisym, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]

/-- The exterior square of a countable representation space is countable. -/
theorem countable_exteriorSquareRepresentation [CharZero k] [Countable (V ⊗[k] V)] :
    Countable (exteriorSquareRepresentation ρ).asModule :=
  ExteriorSquare.antisym_injective.countable

end
end HZFormalization
