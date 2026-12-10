import HZFormalization.InsertionTruncationGrade
import HZFormalization.OreSplitDatum
import HZFormalization.WreathOreResidualDetection

/-! # The pair-detection target in the degree-zero insertion truncation -/

namespace HZFormalization

open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule

variable (C : OreTowerStage.{0})

local notation "T" => OreTowerGroupAlgebra C.successor
local notation "B" => C.successor.carrier
local notation "M" => InsertionModule C ℚ
local notation "F" => insertionSuccessorFiltration C ℚ
local notation "D₀" => C.Fraction
local notation "W₀" => InsertionGrade C ℚ 0
local notation "Q₀" => M ⧸ F 1

/-- A predecessor fraction as a scalar lamp in degree zero. -/
def insertionScalarDegreeZeroOfFraction : D₀ →ₗ[ℚ] W₀ :=
  (TensorProduct.rid ℚ (symmetricInsertionFraction C 0)).symm.toLinearMap.comp
    (symmetricInsertionDiagonalFraction C 0).toLinearMap

theorem insertionScalarDegreeZeroOfFraction_injective :
    Function.Injective (insertionScalarDegreeZeroOfFraction C) :=
  (TensorProduct.rid ℚ (symmetricInsertionFraction C 0)).symm.injective.comp
    (symmetricInsertionDiagonalFraction C 0).toRingHom.injective

@[simp] theorem insertionScalarDegreeZeroOfFraction_apply (p : D₀) :
    insertionScalarDegreeZeroOfFraction C p = symmetricInsertionDiagonalFraction C 0 p ⊗ₜ[ℚ] 1 := by
  rw [insertionScalarDegreeZeroOfFraction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AlgHom.toLinearMap_apply, TensorProduct.rid_symm_apply]

private theorem insertionTruncationCoordinate_zero_injective :
    Function.Injective (insertionTruncationCoordinate C ℚ 0) := by
  have hk (q : Q₀) : q ∈ insertionTruncationKernel C ℚ 0 := by
    obtain ⟨x, rfl⟩ := (F 1).mkQ_surjective q
    exact (mem_insertionTruncationKernel_mkQ C ℚ 0 x).mpr fun n hn => (Nat.not_lt_zero n hn).elim
  intro x y h
  have he : (⟨x, hk x⟩ : insertionTruncationKernel C ℚ 0) = ⟨y, hk y⟩ :=
    (insertionTruncationKernelEquiv C ℚ 0).injective h
  exact congrArg Subtype.val he

/-- Embed a fraction lamp into the degree-zero quotient. -/
def insertionPairTruncationLamp : D₀ →+ Q₀ :=
  (insertionTruncationKernel C ℚ 0).subtype.toAddMonoidHom.comp
    ((insertionTruncationKernelEquiv C ℚ 0).symm.toAddMonoidHom.comp
      (insertionScalarDegreeZeroOfFraction C).toAddMonoidHom)

@[simp] theorem insertionPairTruncationLamp_coord (p : D₀) :
    insertionTruncationCoordinate C ℚ 0 (insertionPairTruncationLamp C p) =
      insertionScalarDegreeZeroOfFraction C p :=
  (insertionTruncationKernelEquiv C ℚ 0).apply_symm_apply _

private theorem insertionTruncationCoordinate_zero_smul (b : B) (q : Q₀) :
    insertionTruncationCoordinate C ℚ 0 (MonoidAlgebra.of ℚ B b • q) =
      insertionDiagonalGradeAction C ℚ 0 b.right (insertionTruncationCoordinate C ℚ 0 q) := by
  obtain ⟨x, rfl⟩ := (F 1).mkQ_surjective q
  rw [← map_smul, insertionTruncationCoordinate_mkQ, insertionTruncationCoordinate_mkQ]
  change insertionSuccessorRepresentation C ℚ (MonoidAlgebra.of ℚ B b) x 0 = _
  rw [insertionSuccessorRepresentation, MonoidAlgebra.lift_of]
  exact insertionSuccessorAction_grade_apply C ℚ b (fun n hn => (Nat.not_lt_zero n hn).elim)

private theorem insertionPairTruncationLamp_smul (b : B) (p : D₀) :
    insertionPairTruncationLamp C ((C.fractionUnits b.right : D₀) * p) =
      MonoidAlgebra.of ℚ B b • insertionPairTruncationLamp C p := by
  apply insertionTruncationCoordinate_zero_injective C
  simp only [insertionTruncationCoordinate_zero_smul, insertionPairTruncationLamp_coord,
    insertionScalarDegreeZeroOfFraction_apply, map_mul, symmetricInsertionDiagonalFraction_unit,
    insertionDiagonalGradeAction_tmul]

variable {A : Type} [Group A] (aToC : A →* C.carrier)

local notation "Z" => oreSplitDatum C.successor (C.successorInclusion.comp aToC) M
local notation "z" => (0 : M →ₗ[T] M)

/-- Send the first detection coordinate to the degree-zero lamp and the second to the normal
factor of the successor group. This is the starting map in the proof of Lemma 6.22. -/
def oreDetectionPairToInsertionTruncation :
    OreDetectionPairGroup C →* (Z).Extension ((F 1).mkQ.comp z) where
  toFun x := ⟨insertionPairTruncationLamp C x.left.toAdd.1, ⟨Multiplicative.ofAdd x.left.toAdd.2, x.right⟩⟩
  map_one' := TwistedExtension.ext (map_zero (insertionPairTruncationLamp C)) rfl
  map_mul' x y := by
    apply TwistedExtension.ext
    · change insertionPairTruncationLamp C (x.left.toAdd.1 + (C.fractionUnits x.right : D₀) * y.left.toAdd.1) =
        insertionPairTruncationLamp C x.left.toAdd.1 +
          MonoidAlgebra.of ℚ B (⟨Multiplicative.ofAdd x.left.toAdd.2, x.right⟩ : B) •
            insertionPairTruncationLamp C y.left.toAdd.1 + (F 1).mkQ 0
      rw [map_zero, add_zero, map_add]
      exact congrArg (fun q : Q₀ => insertionPairTruncationLamp C x.left.toAdd.1 + q)
        (insertionPairTruncationLamp_smul C ⟨Multiplicative.ofAdd x.left.toAdd.2, x.right⟩ y.left.toAdd.1)
    · rfl

@[simp] theorem oreDetectionPairToInsertionTruncation_apply (x : OreDetectionPairGroup C) :
    oreDetectionPairToInsertionTruncation C aToC x =
      ⟨insertionPairTruncationLamp C x.left.toAdd.1, ⟨Multiplicative.ofAdd x.left.toAdd.2, x.right⟩⟩ := rfl

theorem oreDetectionPairToInsertionTruncation_comp_sigma :
    (oreDetectionPairToInsertionTruncation C aToC).comp (SemidirectProduct.inr.comp aToC) =
      (Z).extensionSigma ((F 1).mkQ.comp z) :=
  MonoidHom.ext fun _ => TwistedExtension.ext (map_zero (insertionPairTruncationLamp C)) rfl

end
end HZFormalization
