import HZFormalization.InsertionGrading

/-! # Linearity of insertion in its parameter -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable (C : OreTowerStage.{0})

theorem symmetricFractionInsertion_add (n : ℕ) (p q : C.Fraction) :
    symmetricFractionInsertion C n (p + q) =
      symmetricFractionInsertion C n p + symmetricFractionInsertion C n q := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun ((fractionInsertion C n).map_add p q) (x : InsertionFraction C n)

theorem symmetricFractionInsertion_smul (n : ℕ) (a : ℚ) (p : C.Fraction) :
    symmetricFractionInsertion C n (a • p) = a • symmetricFractionInsertion C n p := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun ((fractionInsertion C n).map_smul a p) (x : InsertionFraction C n)

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

theorem insertionGradeMap_add (n : ℕ) (p q : C.Fraction) :
    insertionGradeMap C V n (p + q) = insertionGradeMap C V n p + insertionGradeMap C V n q := by
  unfold insertionGradeMap
  rw [symmetricFractionInsertion_add, TensorProduct.map_add_left]

set_option synthInstance.maxHeartbeats 300000 in
theorem insertionGradeMap_smul (n : ℕ) (a : ℚ) (p : C.Fraction) :
    insertionGradeMap C V n (a • p) =
      (a • insertionGradeMap C V n p : InsertionGrade C V n →ₗ[ℚ] InsertionGrade C V (n + 1)) := by
  unfold insertionGradeMap
  rw [symmetricFractionInsertion_smul, TensorProduct.map_smul_left]

/-- The rational-linear family of insertion endomorphisms from Lemma 6.11(1). -/
def insertionLinearFamily :
    C.Fraction →ₗ[ℚ] InsertionModule C V →ₗ[ℚ] InsertionModule C V where
  toFun := insertionOperator C V
  map_add' p q := by
    apply LinearMap.ext
    intro x
    funext n
    cases n with
    | zero => exact (add_zero _).symm
    | succ n => exact DFunLike.congr_fun (insertionGradeMap_add C V n p q) (x n)
  map_smul' a p := by
    apply LinearMap.ext
    intro x
    funext n
    cases n with
    | zero =>
      change (0 : InsertionGrade C V 0) = a • (0 : InsertionGrade C V 0)
      exact (smul_zero a).symm
    | succ n =>
      exact DFunLike.congr_fun (insertionGradeMap_smul C V n a p) (x n)

end
end HZFormalization
