import HZFormalization.InsertionCoverDegreeZero
import HZFormalization.InsertionTruncationGrade
import Mathlib.Data.Finsupp.Encodable

/-! # The projective numerator subspace in degree zero -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V]

local notation "S" => MonoidAlgebra ℚ C.carrier
local notation "W" => InsertionGrade C V

/-- The predecessor algebra acts on the homogeneous grade through its diagonal fractions. -/
@[implicit_reducible]
def insertionGradeNumeratorModule (n : ℕ) : Module S (W n) :=
  Module.compHom _ (insertionGradeNumeratorRepresentation C V n).toRingHom

attribute [local instance] insertionGradeNumeratorModule

private theorem insertionGradeNumeratorRepresentation_tmul (n : ℕ) (a : S)
    (x : symmetricInsertionFraction C n) (v : V) :
    insertionGradeNumeratorRepresentation C V n a (x ⊗ₜ[ℚ] v) =
      (symmetricInsertionDiagonalFraction C n (oreFractionNumerator S a) * x) ⊗ₜ[ℚ] v := rfl

private theorem insertionBaseGradeMap_smul (a : S) (z : S ⊗[ℚ] V) :
    insertionBaseGradeMap C V (a • z) = insertionGradeNumeratorRepresentation C V 0 a (insertionBaseGradeMap C V z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [smul_zero, (insertionBaseGradeMap C V).map_zero]
    exact ((insertionGradeNumeratorRepresentation C V 0) a).map_zero.symm
  | tmul x v =>
    rw [TensorProduct.smul_tmul']
    change (insertionBaseNumerator C (a * x) ⊗ₜ[ℚ] v) =
      insertionGradeNumeratorRepresentation C V 0 a (insertionBaseNumerator C x ⊗ₜ[ℚ] v)
    rw [insertionGradeNumeratorRepresentation_tmul, map_mul]
    rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

private def insertionBaseGradeLinearMap : S ⊗[ℚ] V →ₗ[S] W 0 where
  toFun := insertionBaseGradeMap C V
  map_add' := map_add (insertionBaseGradeMap C V)
  map_smul' := insertionBaseGradeMap_smul C V

/-- The rational numerator space of degree zero, with its predecessor-algebra action. -/
def insertionBaseGradeSubmodule : Submodule S (W 0) := (insertionBaseGradeLinearMap C V).range

theorem mem_insertionBaseGradeSubmodule (x : W 0) :
    x ∈ insertionBaseGradeSubmodule C V ↔ x ∈ insertionBaseGrade C V := Iff.rfl

theorem insertionBaseGradeSubmodule_projective : Module.Projective S (insertionBaseGradeSubmodule C V) :=
  Module.Projective.of_equiv (LinearEquiv.ofInjective (insertionBaseGradeLinearMap C V)
    (insertionBaseGradeMap_injective C V))

theorem countable_rationalTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℚ X] [Module ℚ Y] [Countable X] [Countable Y] : Countable (X ⊗[ℚ] Y) := by
  let f (l : List (X × Y)) : X ⊗[ℚ] Y := (l.map fun x => x.1 ⊗ₜ[ℚ] x.2).sum
  have hf : Function.Surjective f := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨[], rfl⟩
    | tmul x y => exact ⟨[(x, y)], by simp [f]⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a ++ b, by simp [f, List.sum_append]⟩
  exact hf.countable

theorem insertionBaseGradeSubmodule_countable [Countable V] : Countable (insertionBaseGradeSubmodule C V) := by
  letI : Countable S := (show Countable (C.carrier →₀ ℚ) from inferInstance)
  letI : Countable (S ⊗[ℚ] V) := countable_rationalTensor
  exact (LinearMap.surjective_rangeRestrict (insertionBaseGradeLinearMap C V)).countable

end
end HZFormalization
