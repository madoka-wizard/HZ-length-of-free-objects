import HZFormalization.InsertionTensorShuffle
import HZFormalization.InsertionExponentialAction
import HZFormalization.InsertionPowersGraded

/-! # Coefficients and homogeneous symbol shuffles when the auxiliary space is rational -/

namespace HZFormalization

open scoped TensorProduct BigOperators nonZeroDivisors

noncomputable section

set_option maxHeartbeats 500000

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

/-- Read a degree of the scalar insertion module in its ambient Ore division ring. -/
def insertionScalarCoefficient (n : ℕ) : InsertionGrade C ℚ n →ₗ[ℚ] InsertionFraction C n :=
  (symmetricInsertionFraction C n).val.toLinearMap.comp (TensorProduct.rid ℚ (symmetricInsertionFraction C n)).toLinearMap

theorem insertionScalarCoefficient_injective (n : ℕ) : Function.Injective (insertionScalarCoefficient C n) :=
  Subtype.val_injective.comp (TensorProduct.rid ℚ (symmetricInsertionFraction C n)).injective

@[simp] theorem insertionScalarCoefficient_tmul (n : ℕ) (x : symmetricInsertionFraction C n) (q : ℚ) :
    insertionScalarCoefficient C n (x ⊗ₜ[ℚ] q) = q • (x : InsertionFraction C n) := by
  simp only [insertionScalarCoefficient, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
    map_smul, AlgHom.toLinearMap_apply, Subalgebra.val_apply]

theorem insertionScalarCoefficient_diagonal (n : ℕ) (g : C.carrier) (x : InsertionGrade C ℚ n) :
    insertionScalarCoefficient C n (insertionDiagonalGradeAction C ℚ n g x) =
      diagonalInsertionFraction C.carrier n g * insertionScalarCoefficient C n x := by
  obtain ⟨a, rfl⟩ := (TensorProduct.rid ℚ (symmetricInsertionFraction C n)).symm.surjective x
  rw [TensorProduct.rid_symm_apply, insertionDiagonalGradeAction_tmul, insertionScalarCoefficient_tmul,
    insertionScalarCoefficient_tmul, one_smul, one_smul]
  rfl

/-- Formula (6.5) on the ambient coefficients of a scalar grade. -/
theorem insertionScalarCoefficient_iterate (n d : ℕ) (p : C.Fraction) (x : InsertionGrade C ℚ n) :
    (↑d.factorial : ℚ)⁻¹ • insertionScalarCoefficient C (n + d) (insertionGradeIterate C ℚ n p d x) =
      insertionDistinguishedShuffle C.carrier
        (coordinateFractionTensor C.carrier d (PiTensorProduct.tprod ℚ (fun _ : Fin d => p)))
        (insertionScalarCoefficient C n x) := by
  obtain ⟨a, rfl⟩ := (TensorProduct.rid ℚ (symmetricInsertionFraction C n)).symm.surjective x
  rw [TensorProduct.rid_symm_apply, insertionGradeIterate, TensorProduct.map_tmul, LinearMap.id_apply,
    insertionScalarCoefficient_tmul, insertionScalarCoefficient_tmul, one_smul, one_smul,
    symmetricFractionInsertionIterate_coe]
  exact fractionInsertionIterate_eq_tensorShuffle C n d p a

end
end HZFormalization
