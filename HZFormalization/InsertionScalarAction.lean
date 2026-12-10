import HZFormalization.InsertionScalarCoefficients
import HZFormalization.InsertionSymbols

/-! # The finite homogeneous decomposition of the scalar insertion action -/

namespace HZFormalization

open scoped TensorProduct BigOperators nonZeroDivisors
open Module

noncomputable section

attribute [local instance] OreTowerStage.oreSet

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 750000

variable (C : OreTowerStage.{0})

local notation "S" => MonoidAlgebra ℚ C.successor.carrier
local notation "U" => InsertionModule C ℚ

private def distinguishedShuffleLinear (n d : ℕ) (y : InsertionFraction C n) :
    GroupPowerFraction C.carrier (Fin d) →ₗ[ℚ] InsertionFraction C (n + d) :=
  ∑ s : InsertionSubset n d,
    (LinearMap.mulRight ℚ (groupPowerFractionMap C.carrier
      (distinguishedCoordinateEmbedding (insertionSubsetComplement s)) y)).comp
      (groupPowerFractionAlgHom C.carrier (positiveCoordinateEmbedding (insertionSubsetInclude s))).toLinearMap

@[simp] private theorem distinguishedShuffleLinear_apply (n d : ℕ) (y : InsertionFraction C n)
    (a : GroupPowerFraction C.carrier (Fin d)) :
    distinguishedShuffleLinear C n d y a = insertionDistinguishedShuffle C.carrier a y := by
  simp only [distinguishedShuffleLinear, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, insertionDistinguishedShuffle]
  rfl

/-- Evaluate the double sum in (6.7) on a finitely supported family of degree symbols. -/
def insertionShuffleFamilyLinear (n d : ℕ) (y : InsertionFraction C n) :
    (C.carrier →₀ GroupPowerFraction C.carrier (Fin d)) →ₗ[ℚ] InsertionFraction C (n + d) :=
  Finsupp.lsum ℕ fun g => distinguishedShuffleLinear C n d (diagonalInsertionFraction C.carrier n g * y)

theorem insertionShuffleFamilyLinear_apply (n d : ℕ) (y : InsertionFraction C n)
    (a : C.carrier →₀ GroupPowerFraction C.carrier (Fin d)) :
    insertionShuffleFamilyLinear C n d y a =
      ∑ g ∈ a.support, insertionDistinguishedShuffle C.carrier (a g) (diagonalInsertionFraction C.carrier n g * y) := by
  simp only [insertionShuffleFamilyLinear, Finsupp.lsum_apply, Finsupp.sum, distinguishedShuffleLinear_apply]

@[simp] theorem insertionShuffleFamilyLinear_single (n d : ℕ) (y : InsertionFraction C n)
    (g : C.carrier) (a : GroupPowerFraction C.carrier (Fin d)) :
    insertionShuffleFamilyLinear C n d y (Finsupp.single g a) =
      insertionDistinguishedShuffle C.carrier a (diagonalInsertionFraction C.carrier n g * y) := by
  simp only [insertionShuffleFamilyLinear, Finsupp.lsum_single, distinguishedShuffleLinear_apply]

private def scalarDegreeTermMonomial (m k : ℕ) (x : U) (b : C.successor.carrier) : InsertionFraction C m :=
  (k.factorial : ℚ)⁻¹ • insertionScalarCoefficient C m
    (((insertionOperator C ℚ b.left.toAdd) ^ k) (insertionDiagonalAction C ℚ b.right x) m)

/-- The summand of insertion-power degree `k` in the output component `m`. -/
def insertionScalarDegreeTerm (m k : ℕ) (x : U) : S →ₗ[ℚ] InsertionFraction C m :=
  (Finsupp.linearCombination ℚ (scalarDegreeTermMonomial C m k x)).comp
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp] private theorem insertionScalarDegreeTerm_single (m k : ℕ) (x : U) (b : C.successor.carrier) (q : ℚ) :
    insertionScalarDegreeTerm C m k x (MonoidAlgebra.single b q) = q • scalarDegreeTermMonomial C m k x b :=
  Finsupp.linearCombination_single ℚ q b

/-- The ambient coefficient of the full successor action, linear in the group-algebra input. -/
def insertionScalarActionCoefficient (m : ℕ) (x : U) : S →ₗ[ℚ] InsertionFraction C m :=
  (insertionScalarCoefficient C m).comp ((LinearMap.proj m).comp
    ((LinearMap.applyₗ (R := ℚ) (M₂ := U) x).comp (insertionSuccessorRepresentation C ℚ).toLinearMap))

theorem insertionScalarActionCoefficient_eq_sum (m : ℕ) (x : U) (a : S) :
    insertionScalarActionCoefficient C m x a = ∑ k ∈ Finset.range (m + 1), insertionScalarDegreeTerm C m k x a := by
  have h : insertionScalarActionCoefficient C m x =
      ∑ k ∈ Finset.range (m + 1), insertionScalarDegreeTerm C m k x := by
    apply (MonoidAlgebra.basis C.successor.carrier ℚ).ext
    intro b
    rw [MonoidAlgebra.basis_apply, LinearMap.sum_apply]
    simp only [insertionScalarDegreeTerm_single, one_smul, scalarDegreeTermMonomial]
    change insertionScalarCoefficient C m
      ((insertionSuccessorRepresentation C ℚ) (MonoidAlgebra.of ℚ C.successor.carrier b) x m) = _
    rw [insertionSuccessorRepresentation, MonoidAlgebra.lift_of]
    change insertionScalarCoefficient C m
      (GradedExponential.exp (InsertionGrade C ℚ) (insertionOperator C ℚ b.left.toAdd)
        (insertionDiagonalAction C ℚ b.right x) m) = _
    rw [GradedExponential.exp_apply, map_sum]
    simp only [map_smul]
  simpa only [LinearMap.sum_apply] using DFunLike.congr_fun h a

/-- Each homogeneous summand is the double shuffle for the corresponding degree-symbol family. -/
theorem insertionScalarDegreeTerm_eq_shuffle (n d : ℕ) (x : U) (a : S) :
    insertionScalarDegreeTerm C (n + d) d x a =
      insertionShuffleFamilyLinear C n d (insertionScalarCoefficient C n (x n)) (insertionSymbolFamily C d a) := by
  have h : insertionScalarDegreeTerm C (n + d) d x =
      (insertionShuffleFamilyLinear C n d (insertionScalarCoefficient C n (x n))).comp (insertionSymbolFamily C d) := by
    apply (MonoidAlgebra.basis C.successor.carrier ℚ).ext
    intro b
    simp only [MonoidAlgebra.basis_apply, LinearMap.comp_apply, insertionScalarDegreeTerm_single,
      insertionSymbolFamily_single, one_smul, insertionShuffleFamilyLinear_single, scalarDegreeTermMonomial]
    rw [insertionOperator_pow_apply_add, insertionScalarCoefficient_iterate]
    rw [insertionDiagonalAction_apply, insertionScalarCoefficient_diagonal]
    rfl
  exact DFunLike.congr_fun h a

end
end HZFormalization
