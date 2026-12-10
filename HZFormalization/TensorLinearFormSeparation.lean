import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # A nonzero tensor is detected by a linear form on its right factor -/

namespace HZFormalization

open scoped TensorProduct
open Module

noncomputable section

variable {K A V : Type*} [Field K] [AddCommGroup A] [AddCommGroup V] [Module K A] [Module K V]

/-- Applying a suitable linear form to the right factor preserves a nonzero tensor. -/
theorem exists_linearForm_map_tensor_ne_zero (z : A ⊗[K] V) (hz : z ≠ 0) :
    ∃ f : V →ₗ[K] K, TensorProduct.map (LinearMap.id : A →ₗ[K] A) f z ≠ 0 := by
  let b := Free.chooseBasis K A
  let c := Free.chooseBasis K V
  let B := b.tensorProduct c
  have hB : B.repr z ≠ 0 := fun h => hz (B.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨⟨i, j⟩, hij⟩ := Finsupp.support_nonempty_iff.mpr hB
  let f := c.coord j
  refine ⟨f, fun h => ?_⟩
  have he : (b.coord i).comp ((TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map LinearMap.id f)) =
      B.coord (i, j) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, map_smul, f, Basis.coord_apply, B, Basis.tensorProduct_repr_tmul_apply]
  have hez := DFunLike.congr_fun he z
  change (b.coord i) ((TensorProduct.rid K A) (TensorProduct.map LinearMap.id f z)) = B.repr z (i, j) at hez
  rw [h, map_zero, map_zero] at hez
  exact (Finsupp.mem_support_iff.mp hij) hez.symm

end
end HZFormalization
