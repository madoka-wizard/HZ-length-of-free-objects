import HZFormalization.InsertionPartialInvariantModel
import HZFormalization.InsertionPartialFiltration
import HZFormalization.PartialCoordinateTensorProjectivity

/-! # The projective tensor model of the positive partial insertion grades -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors

noncomputable section

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 650000

attribute [local instance] OreTowerStage.oreSet partialCoordinateDiagonalModule partialCoordinateDiagonalTower

local instance invariantTensorIndicesNontrivial (n : ℕ) : Nontrivial (InsertionIndices (n + 1)) :=
  ⟨⟨none, some 0, by simp⟩⟩

variable (C : OreTowerStage.{0}) (V : Type*) [AddCommGroup V] [Module ℚ V]

local notation "S" => MonoidAlgebra ℚ C.carrier

/-- The fixed partial coefficients with a rational auxiliary tensor factor are projective. -/
theorem insertionPartialInvariantModel_tensor_projective (n : ℕ) :
    Module.Projective S (↥(insertionPartialInvariantModel C n) ⊗[ℚ] V) :=
  partialCoordinateFixed_tensor_projective C.carrier (InsertionIndices (n + 1)) (insertionIndexPerm (n + 1)) V

/-- View the fixed partial coefficient in the symmetric coefficient space. -/
def insertionPartialInvariantModelToSymmetric (n : ℕ) :
    insertionPartialInvariantModel C n →ₗ[ℚ] symmetricInsertionFraction C (n + 1) where
  toFun x := ((insertionPartialInvariantModelEquiv C n).symm x).val
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem insertionPartialInvariantModelToSymmetric_injective (n : ℕ) :
    Function.Injective (insertionPartialInvariantModelToSymmetric C n) :=
  Subtype.val_injective.comp (insertionPartialInvariantModelEquiv C n).symm.injective

/-- Embed the tensor of the projective model into the homogeneous insertion grade. -/
def insertionPartialInvariantTensorEmbedding (n : ℕ) :
    ↥(insertionPartialInvariantModel C n) ⊗[ℚ] V →ₗ[ℚ] InsertionGrade C V (n + 1) :=
  TensorProduct.map (insertionPartialInvariantModelToSymmetric C n) LinearMap.id

theorem insertionPartialInvariantTensorEmbedding_range (n : ℕ) :
    (insertionPartialInvariantTensorEmbedding C V n).range = insertionPartialGrade C V (n + 1) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact (insertionPartialGrade C V (n + 1)).zero_mem
    | tmul a v =>
      let b := (insertionPartialInvariantModelEquiv C n).symm a
      exact ⟨b ⊗ₜ[ℚ] v, by simp only [insertionPartialGradeMap, insertionPartialInvariantTensorEmbedding,
        TensorProduct.map_tmul, LinearMap.id_apply]; rfl⟩
    | add x y hx hy => rw [map_add]; exact (insertionPartialGrade C V (n + 1)).add_mem hx hy
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact (insertionPartialInvariantTensorEmbedding C V n).range.zero_mem
    | tmul a v =>
      refine ⟨(insertionPartialInvariantModelEquiv C n a) ⊗ₜ[ℚ] v, ?_⟩
      simp only [insertionPartialGradeMap, insertionPartialInvariantTensorEmbedding, TensorProduct.map_tmul,
        LinearMap.id_apply, insertionPartialInvariantModelToSymmetric, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply]
      rfl
    | add x y hx hy => rw [map_add]; exact (insertionPartialInvariantTensorEmbedding C V n).range.add_mem hx hy

end
end HZFormalization
