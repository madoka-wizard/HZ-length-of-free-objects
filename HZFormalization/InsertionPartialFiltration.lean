import HZFormalization.InsertionPartialCoefficients
import HZFormalization.InsertionExponentialAction
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Stability of the partial-coordinate filtration in positive degree -/

namespace HZFormalization

open scoped TensorProduct BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

variable (C : OreTowerStage.{0}) (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- The natural map from the tensor product over the partial coefficients to its full grade. -/
def insertionPartialGradeMap (n : ℕ) :
    insertionPartialCoefficientAlgebra C n ⊗[ℚ] V →ₗ[ℚ] InsertionGrade C V n :=
  TensorProduct.map (insertionPartialCoefficientAlgebra C n).val.toLinearMap LinearMap.id

/-- The image of the partial-coefficient tensor product in the homogeneous grade. -/
def insertionPartialGrade (n : ℕ) : Submodule ℚ (InsertionGrade C V n) :=
  LinearMap.range (insertionPartialGradeMap C V n)

theorem insertionPartialGrade_tmul (n : ℕ) (a : symmetricInsertionFraction C n)
    (ha : a ∈ insertionPartialCoefficientAlgebra C n) (v : V) :
    a ⊗ₜ[ℚ] v ∈ insertionPartialGrade C V n := by
  refine ⟨(⟨a, ha⟩ : insertionPartialCoefficientAlgebra C n) ⊗ₜ[ℚ] v, ?_⟩
  rw [insertionPartialGradeMap, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

theorem insertionGradeIterate_mem_partial (n d : ℕ) (p : C.Fraction) (x : InsertionGrade C V n)
    (hd : 0 < d) :
    insertionGradeIterate C V n p d x ∈ insertionPartialGrade C V (n + d) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact (insertionPartialGrade C V _).zero_mem
  | tmul a v =>
    rw [insertionGradeIterate, TensorProduct.map_tmul, LinearMap.id_apply]
    exact insertionPartialGrade_tmul C V _ _
      (symmetricFractionInsertionIterate_mem_partial C n d p a hd) v
  | add x y hx hy =>
    rw [map_add]
    exact (insertionPartialGrade C V _).add_mem hx hy

theorem insertionDiagonalGradeAction_mem_partial (n : ℕ) (hn : 0 < n) (g : C.carrier)
    {x : InsertionGrade C V n} (hx : x ∈ insertionPartialGrade C V n) :
    insertionDiagonalGradeAction C V n g x ∈ insertionPartialGrade C V n := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact (insertionPartialGrade C V n).zero_mem
  | tmul a v =>
    rw [insertionPartialGradeMap, TensorProduct.map_tmul, LinearMap.id_apply,
      insertionDiagonalGradeAction_tmul]
    exact insertionPartialGrade_tmul C V n _ ((insertionPartialCoefficientAlgebra C n).mul_mem
      (symmetricInsertionDiagonal_mem_partial C n g hn) a.property) v
  | add x y hx hy =>
    rw [map_add, map_add]
    exact (insertionPartialGrade C V n).add_mem hx hy

theorem insertionExpAction_mem_partial (n : ℕ) (p : Multiplicative C.Fraction)
    (x : InsertionModule C V) (hx : x n ∈ insertionPartialGrade C V n) :
    insertionExpAction C V p x n ∈ insertionPartialGrade C V n := by
  change GradedExponential.exp (InsertionGrade C V) (insertionOperator C V p.toAdd) x n ∈
    insertionPartialGrade C V n
  rw [GradedExponential.exp_apply]
  apply (insertionPartialGrade C V n).sum_mem
  intro d hd
  apply (insertionPartialGrade C V n).smul_mem
  by_cases h : d = 0
  · subst d
    simpa only [pow_zero, Module.End.one_apply] using hx
  · have hdle : d ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
    rw [← Nat.sub_add_cancel hdle, insertionOperator_pow_apply_add]
    exact insertionGradeIterate_mem_partial C V (n - d) d p.toAdd (x (n - d)) (Nat.pos_of_ne_zero h)

theorem insertionSuccessorAction_mem_partial (n : ℕ) (hn : 0 < n) (b : C.successor.carrier)
    (x : InsertionModule C V) (hx : x n ∈ insertionPartialGrade C V n) :
    (insertionSuccessorAction C V b : Module.End ℚ (InsertionModule C V)) x n ∈
      insertionPartialGrade C V n :=
  insertionExpAction_mem_partial C V n b.left (insertionDiagonalAction C V b.right x)
    (insertionDiagonalGradeAction_mem_partial C V n hn b.right hx)

theorem insertionSuccessorRepresentation_mem_partial (n : ℕ) (hn : 0 < n)
    (a : MonoidAlgebra ℚ C.successor.carrier) (x : InsertionModule C V)
    (hx : x n ∈ insertionPartialGrade C V n) :
    insertionSuccessorRepresentation C V a x n ∈ insertionPartialGrade C V n := by
  induction a using MonoidAlgebra.induction_on with
  | hM b =>
    change (MonoidAlgebra.lift ℚ (Module.End ℚ (InsertionModule C V)) C.successor.carrier _)
      (MonoidAlgebra.of ℚ C.successor.carrier b) x n ∈ insertionPartialGrade C V n
    rw [MonoidAlgebra.lift_of]
    exact insertionSuccessorAction_mem_partial C V n hn b x hx
  | hadd a b ha hb =>
    rw [map_add (insertionSuccessorRepresentation C V), LinearMap.add_apply, Pi.add_apply]
    exact (insertionPartialGrade C V n).add_mem ha hb
  | hsmul q a ha =>
    rw [map_smul (insertionSuccessorRepresentation C V), LinearMap.smul_apply, Pi.smul_apply]
    exact (insertionPartialGrade C V n).smul_mem q ha

local instance insertionPartialModuleInstance :
    Module (MonoidAlgebra ℚ C.successor.carrier) (InsertionModule C V) :=
  insertionSuccessorModule C V

/-- Restrict only the chosen degree to the partial-coordinate subspace. -/
def insertionSuccessorPartialProduct (n : ℕ) (hn : 0 < n) :
    Submodule (MonoidAlgebra ℚ C.successor.carrier) (InsertionModule C V) where
  carrier := {x | x n ∈ insertionPartialGrade C V n}
  zero_mem' := (insertionPartialGrade C V n).zero_mem
  add_mem' hx hy := (insertionPartialGrade C V n).add_mem hx hy
  smul_mem' a x hx := insertionSuccessorRepresentation_mem_partial C V n hn a x hx

theorem insertionSuccessorFiltration_le_partialProduct (n : ℕ) (hn : 0 < n) :
    insertionSuccessorFiltration C V (n + 1) ≤ insertionSuccessorPartialProduct C V n hn := by
  intro x hx
  change x n ∈ insertionPartialGrade C V n
  rw [show x n = 0 from hx n (Nat.lt_succ_self n)]
  exact (insertionPartialGrade C V n).zero_mem

/-- The submodule of the truncation whose highest component belongs to the partial grade. -/
def insertionSuccessorPartialTruncation (n : ℕ) (hn : 0 < n) :
    Submodule (MonoidAlgebra ℚ C.successor.carrier)
      (InsertionModule C V ⧸ insertionSuccessorFiltration C V (n + 1)) :=
  (insertionSuccessorPartialProduct C V n hn).map (insertionSuccessorFiltration C V (n + 1)).mkQ

end
end HZFormalization
