import HZFormalization.InsertionPowers
import HZFormalization.InsertionGrading

/-! # The factorial formula on the homogeneous tensor grades -/

namespace HZFormalization

open scoped TensorProduct BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

variable (C : OreTowerStage.{0})

/-- Repeated insertion between the invariant coefficient spaces. -/
def symmetricFractionInsertionIterate (n : ℕ) (p : C.Fraction) :
    (d : ℕ) → symmetricInsertionFraction C n →ₗ[ℚ] symmetricInsertionFraction C (n + d)
  | 0 => LinearMap.id
  | d + 1 => (symmetricFractionInsertion C (n + d) p).comp (symmetricFractionInsertionIterate n p d)

theorem symmetricFractionInsertionIterate_coe (n d : ℕ) (p : C.Fraction)
    (x : symmetricInsertionFraction C n) :
    (symmetricFractionInsertionIterate C n p d x : InsertionFraction C (n + d)) =
      fractionInsertionIterate C n p d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (symmetricFractionInsertion C (n + d) p (symmetricFractionInsertionIterate C n p d x) :
      InsertionFraction C (n + (d + 1))) = fractionInsertionIterate C n p (d + 1) x
    rw [symmetricFractionInsertion_coe, ih, fractionInsertionIterate_succ]

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- Repeated insertion on one homogeneous tensor grade. -/
def insertionGradeIterate (n : ℕ) (p : C.Fraction) (d : ℕ) :
    InsertionGrade C V n →ₗ[ℚ] InsertionGrade C V (n + d) :=
  TensorProduct.map (symmetricFractionInsertionIterate C n p d) LinearMap.id

@[simp] theorem insertionGradeIterate_zero (n : ℕ) (p : C.Fraction) :
    insertionGradeIterate C V n p 0 = LinearMap.id := by
  change TensorProduct.map LinearMap.id LinearMap.id = _
  exact TensorProduct.map_id

theorem insertionGradeIterate_succ (n d : ℕ) (p : C.Fraction) :
    insertionGradeIterate C V n p (d + 1) =
      (insertionGradeMap C V (n + d) p).comp (insertionGradeIterate C V n p d) := by
  change TensorProduct.map ((symmetricFractionInsertion C (n + d) p).comp
      (symmetricFractionInsertionIterate C n p d)) LinearMap.id =
    (TensorProduct.map (symmetricFractionInsertion C (n + d) p) LinearMap.id).comp
      (TensorProduct.map (symmetricFractionInsertionIterate C n p d) LinearMap.id)
  rw [← TensorProduct.map_comp, LinearMap.id_comp]

/-- The degree `n + d` component of the power of insertion comes from degree `n`. -/
theorem insertionOperator_pow_apply_add (n d : ℕ) (p : C.Fraction) (x : InsertionModule C V) :
    ((insertionOperator C V p ^ d) x) (n + d) = insertionGradeIterate C V n p d (x n) := by
  induction d with
  | zero => simp only [pow_zero, Module.End.one_apply, Nat.add_zero, insertionGradeIterate_zero,
      LinearMap.id_apply]
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply, insertionGradeIterate_succ, LinearMap.comp_apply]
    change insertionGradeMap C V (n + d) p (((insertionOperator C V p ^ d) x) (n + d)) = _
    rw [ih]

/-- The coefficient inclusion on a homogeneous tensor grade. -/
def insertionGradeAmbient (n : ℕ) :
    InsertionGrade C V n →ₗ[ℚ] InsertionFraction C n ⊗[ℚ] V :=
  TensorProduct.map (symmetricInsertionFraction C n).val.toLinearMap LinearMap.id

/-- Formula (6.5) on pure tensors in the homogeneous grade, evaluated in ambient coefficients. -/
theorem insertionGradeIterate_factorial_formula (n d : ℕ) (p : C.Fraction)
    (x : symmetricInsertionFraction C n) (v : V) :
    (↑d.factorial : ℚ)⁻¹ •
      insertionGradeAmbient C V (n + d) (insertionGradeIterate C V n p d (x ⊗ₜ[ℚ] v)) =
      (∑ s : InsertionSubset n d, fractionInsertionSubsetTerm C s p x) ⊗ₜ[ℚ] v := by
  unfold insertionGradeAmbient insertionGradeIterate
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  change _ • ((symmetricFractionInsertionIterate C n p d x : InsertionFraction C (n + d)) ⊗ₜ[ℚ] v) = _
  rw [TensorProduct.smul_tmul', symmetricFractionInsertionIterate_coe,
    fractionInsertionIterate_factorial_formula]

end
end HZFormalization
