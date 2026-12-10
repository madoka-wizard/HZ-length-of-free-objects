import HZFormalization.InsertionFreeCover
import HZFormalization.SemidirectModuleCoinvariants
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Flat.Basic

/-! # The degree-zero coefficient of the free insertion cover -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors
open Module

noncomputable section

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule

variable (C : OreTowerStage.{0})

local notation "S" => MonoidAlgebra ℚ C.successor.carrier
local notation "A" => MonoidAlgebra ℚ C.carrier
local notation "φ" => divisionSuccessorAction C.fractionUnits

/-- The rational scalar action is compatible with the action of the successor algebra. -/
theorem insertionSuccessorModule_isScalarTower (V : Type*) [AddCommGroup V] [Module ℚ V] :
    IsScalarTower ℚ S (InsertionModule C V) := by
  constructor
  intro q a x
  change insertionSuccessorRepresentation C V (q • a) x = q • insertionSuccessorRepresentation C V a x
  exact DFunLike.congr_fun (map_smul (insertionSuccessorRepresentation C V) q a) x

local instance (V : Type*) [AddCommGroup V] [Module ℚ V] : IsScalarTower ℚ S (InsertionModule C V) :=
  insertionSuccessorModule_isScalarTower C V

/-- The degree-zero numerator tensor map is injective. -/
theorem insertionBaseGradeMap_injective (V : Type*) [AddCommGroup V] [Module ℚ V] :
    Function.Injective (insertionBaseGradeMap C V) := by
  have h : Function.Injective (insertionBaseNumerator C) :=
    (symmetricInsertionDiagonalFraction C 0).toRingHom.injective.comp oreFractionNumerator_injective
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := V)
    (insertionBaseNumerator C).toLinearMap h

variable (ι : Type*)

local notation "V" => ι →₀ ℚ

private def insertionBaseFinsuppEquiv : A ⊗[ℚ] V ≃ₗ[ℚ] ι →₀ A := by
  classical
  exact TensorProduct.finsuppScalarRight ℚ ℚ A ι

/-- The numerator embedding expressed on the free module over the quotient group algebra. -/
def insertionBaseFinsuppEmbedding : (ι →₀ A) →ₗ[ℚ] InsertionGrade C V 0 :=
  (insertionBaseGradeMap C V).comp (insertionBaseFinsuppEquiv C ι).symm.toLinearMap

theorem insertionBaseFinsuppEmbedding_injective : Function.Injective (insertionBaseFinsuppEmbedding C ι) :=
  (insertionBaseGradeMap_injective C V).comp (insertionBaseFinsuppEquiv C ι).symm.injective

/-- The zero-degree component of the free cover. -/
def insertionFreeCoverDegreeZero : (ι →₀ S) →ₗ[ℚ] InsertionGrade C V 0 :=
  (LinearMap.proj 0).comp ((insertionFreeCover C ι).restrictScalars ℚ)

theorem insertionFreeCoverDegreeZero_eq_projection : insertionFreeCoverDegreeZero C ι =
    (insertionBaseFinsuppEmbedding C ι).comp (normalFactorFreeProjection φ ι) := by
  classical
  apply Finsupp.lhom_ext'
  intro i
  apply (MonoidAlgebra.basis C.successor.carrier ℚ).ext
  intro b
  simp only [MonoidAlgebra.basis_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
  change insertionFreeCover C ι (Finsupp.single i (MonoidAlgebra.single b 1)) 0 =
    insertionBaseFinsuppEmbedding C ι (normalFactorFreeProjection φ ι (Finsupp.single i (MonoidAlgebra.single b 1)))
  rw [insertionFreeCover_single]
  change insertionSuccessorRepresentation C V (MonoidAlgebra.of ℚ C.successor.carrier b)
      (insertionFreeCoverGenerator C ι i) 0 =
    insertionBaseFinsuppEmbedding C ι (normalFactorFreeProjection φ ι (Finsupp.single i (MonoidAlgebra.of ℚ C.successor.carrier b)))
  rw [insertionSuccessorRepresentation, MonoidAlgebra.lift_of]
  change (insertionSuccessorAction C V b : Module.End ℚ (InsertionModule C V)) (insertionFreeCoverGenerator C ι i) 0 = _
  rw [insertionSuccessorAction_grade_apply C V b (fun n hn => (Nat.not_lt_zero n hn).elim),
    insertionFreeCoverGenerator, Pi.single_eq_same, insertionDiagonalGradeAction_tmul, mul_one]
  have h : normalFactorFreeProjection φ ι (Finsupp.single i (MonoidAlgebra.of ℚ C.successor.carrier b)) =
      Finsupp.single i (MonoidAlgebra.of ℚ C.carrier b.right) := by
    change Finsupp.mapRange (semidirectGroupAlgebraProjection φ).toLinearMap (map_zero _)
      (Finsupp.single i (MonoidAlgebra.of ℚ C.successor.carrier b)) = _
    rw [Finsupp.mapRange_single, AlgHom.toLinearMap_apply]
    exact congrArg (Finsupp.single i) (semidirectGroupAlgebraProjection_of φ b)
  rw [h, insertionBaseFinsuppEmbedding, LinearMap.comp_apply, LinearEquiv.coe_coe, insertionBaseFinsuppEquiv,
    TensorProduct.finsuppScalarRight_symm_apply_single, insertionBaseGradeMap, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply, insertionBaseNumerator_of, LinearMap.id_apply]

end
end HZFormalization
