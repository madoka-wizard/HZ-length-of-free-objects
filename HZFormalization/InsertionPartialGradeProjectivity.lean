import HZFormalization.InsertionBaseGradeProjectivity
import HZFormalization.InsertionPartialInvariantTensorModel
import Mathlib.RingTheory.Flat.Basic

/-! # Projectivity of the positive partial insertion grades -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors

noncomputable section

section

variable {S X L V : Type*} [Ring S]
  [AddCommGroup X] [Module ℚ X] [Module S X] [SMulCommClass ℚ S X]
  [Ring L] [Algebra ℚ L] [AddCommGroup V] [Module ℚ V]

/-- The right tensor extension of an intertwiner respects left multiplication. -/
theorem rTensor_smul_of_mul_intertwining (a : S) (b : L) (f : X →ₗ[ℚ] L)
    (hf : ∀ x, f (a • x) = b * f x) (z : X ⊗[ℚ] V) :
    f.rTensor V (a • z) = (Module.End.rTensorAlgHom ℚ L V (Algebra.lmul ℚ L b)) (f.rTensor V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul x v =>
    change (f (a • x) ⊗ₜ[ℚ] v) = (b * f x) ⊗ₜ[ℚ] v
    rw [hf]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

end


set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] OreTowerStage.oreSet partialCoordinateDiagonalModule partialCoordinateDiagonalTower insertionGradeNumeratorModule

variable (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V]

local notation "S" => MonoidAlgebra ℚ C.carrier
local notation "W" => InsertionGrade C V

private instance numeratorGradeIndicesNontrivial (n : ℕ) : Nontrivial (InsertionIndices (n + 1)) :=
  ⟨⟨none, some 0, by simp⟩⟩

private instance numeratorModelTensorModule (n : ℕ) :
    Module S (↥(insertionPartialInvariantModel C n) ⊗[ℚ] V) :=
  TensorProduct.leftModule

private theorem insertionDiagonalNumerator_eq_partial (n : ℕ) (a : S) :
    (symmetricInsertionDiagonalFraction C (n + 1) (oreFractionNumerator S a) : InsertionFraction C (n + 1)) =
      diagonalIntoPowerAlgHom C.carrier (InsertionIndices (n + 1)) a := by
  let f : S →ₐ[ℚ] C.Fraction := { oreFractionNumerator S with
    commutes' := (oreFractionNumerator S).map_rat_algebraMap }
  let h := (symmetricInsertionFraction C (n + 1)).val.comp ((symmetricInsertionDiagonalFraction C (n + 1)).comp f)
  have he : h = diagonalIntoPowerAlgHom C.carrier (InsertionIndices (n + 1)) := by
    apply MonoidAlgebra.algHom_ext
    intro g
    change (symmetricInsertionDiagonalFraction C (n + 1) (C.fractionUnits g : C.Fraction) :
      InsertionFraction C (n + 1)) = diagonalIntoPowerAlgHom C.carrier (InsertionIndices (n + 1))
        (MonoidAlgebra.of ℚ C.carrier g)
    rw [symmetricInsertionDiagonalFraction_unit, diagonalIntoPowerAlgHom_of]
    rfl
  exact DFunLike.congr_fun he a

private theorem insertionPartialInvariantModelToSymmetric_smul (n : ℕ) (a : S)
    (x : insertionPartialInvariantModel C n) :
    insertionPartialInvariantModelToSymmetric C n (a • x) =
      symmetricInsertionDiagonalFraction C (n + 1) (oreFractionNumerator S a) *
        insertionPartialInvariantModelToSymmetric C n x := by
  apply Subtype.ext
  change ((a • x.val : groupPowerPartialSubalgebra C.carrier (InsertionIndices (n + 1))) :
    InsertionFraction C (n + 1)) =
    (symmetricInsertionDiagonalFraction C (n + 1) (oreFractionNumerator S a) : InsertionFraction C (n + 1)) * x.val.val
  rw [partialCoordinate_smul_val, insertionDiagonalNumerator_eq_partial, diagonalIntoPowerAlgHom_apply]

private theorem insertionPartialInvariantTensorEmbedding_smul (n : ℕ) (a : S)
    (z : ↥(insertionPartialInvariantModel C n) ⊗[ℚ] V) :
    insertionPartialInvariantTensorEmbedding C V n (a • z) =
      insertionGradeNumeratorRepresentation C V (n + 1) a (insertionPartialInvariantTensorEmbedding C V n z) := by
  exact rTensor_smul_of_mul_intertwining (V := V) a
    (symmetricInsertionDiagonalFraction C (n + 1) (oreFractionNumerator S a))
    (insertionPartialInvariantModelToSymmetric C n)
    (insertionPartialInvariantModelToSymmetric_smul C n a) z

private def insertionPartialInvariantTensorLinearMap (n : ℕ) :
    ↥(insertionPartialInvariantModel C n) ⊗[ℚ] V →ₗ[S] W (n + 1) where
  toFun := insertionPartialInvariantTensorEmbedding C V n
  map_add' := map_add (insertionPartialInvariantTensorEmbedding C V n)
  map_smul' := insertionPartialInvariantTensorEmbedding_smul C V n

/-- The rational partial numerator space in positive degree, with its predecessor-algebra action. -/
def insertionPartialGradeSubmodule (n : ℕ) : Submodule S (W (n + 1)) :=
  (insertionPartialInvariantTensorLinearMap C V n).range

theorem mem_insertionPartialGradeSubmodule (n : ℕ) (x : W (n + 1)) :
    x ∈ insertionPartialGradeSubmodule C V n ↔ x ∈ insertionPartialGrade C V (n + 1) := by
  change x ∈ (insertionPartialInvariantTensorEmbedding C V n).range ↔ _
  rw [insertionPartialInvariantTensorEmbedding_range]

private theorem insertionPartialInvariantTensorLinearMap_injective (n : ℕ) :
    Function.Injective (insertionPartialInvariantTensorLinearMap C V n) := by
  change Function.Injective ((insertionPartialInvariantModelToSymmetric C n).rTensor V)
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := V)
    (insertionPartialInvariantModelToSymmetric C n) (insertionPartialInvariantModelToSymmetric_injective C n)

theorem insertionPartialGradeSubmodule_projective (n : ℕ) : Module.Projective S (insertionPartialGradeSubmodule C V n) := by
  letI := insertionPartialInvariantModel_tensor_projective C V n
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective (insertionPartialInvariantTensorLinearMap C V n)
    (insertionPartialInvariantTensorLinearMap_injective C V n))

theorem insertionPartialGradeSubmodule_countable (n : ℕ) [Countable V] :
    Countable (insertionPartialGradeSubmodule C V n) := by
  letI := insertionPartialInvariantModel_countable C n
  letI : Countable (↥(insertionPartialInvariantModel C n) ⊗[ℚ] V) := countable_rationalTensor
  exact (LinearMap.surjective_rangeRestrict (insertionPartialInvariantTensorLinearMap C V n)).countable

end
end HZFormalization
