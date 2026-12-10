import HZFormalization.InsertionDiagonal
import HZFormalization.InsertionGrading
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Diagonal equivariance of the insertion module -/

namespace HZFormalization

open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable (C : OreTowerStage.{0})

/-- The diagonal group element as a unit-valued element of the invariant coefficient algebra. -/
def symmetricInsertionDiagonal (n : ℕ) : C.carrier →* symmetricInsertionFraction C n where
  toFun g := ⟨insertionDiagonal C n g, insertionDiagonal_mem_symmetric C n g⟩
  map_one' := Subtype.ext (congrArg Units.val (map_one (insertionDiagonal C n)))
  map_mul' g h := Subtype.ext (congrArg Units.val (map_mul (insertionDiagonal C n) g h))

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- The diagonal action on a homogeneous tensor grade. -/
def insertionDiagonalGradeAction (n : ℕ) : C.carrier →* Module.End ℚ (InsertionGrade C V n) :=
  ((Module.End.rTensorAlgHom ℚ (symmetricInsertionFraction C n) V).toMonoidHom.comp
    (Algebra.lmul ℚ (symmetricInsertionFraction C n)).toMonoidHom).comp (symmetricInsertionDiagonal C n)

@[simp] theorem insertionDiagonalGradeAction_tmul (n : ℕ) (g : C.carrier)
    (x : symmetricInsertionFraction C n) (v : V) :
    insertionDiagonalGradeAction C V n g (x ⊗ₜ[ℚ] v) =
      (symmetricInsertionDiagonal C n g * x) ⊗ₜ[ℚ] v := rfl

/-- Insertion is diagonally equivariant on each homogeneous grade. -/
theorem insertionGradeMap_diagonal (n : ℕ) (g : C.carrier) (p : C.Fraction) :
    (insertionGradeMap C V n ((C.fractionUnits g : C.Fraction) * p)).comp
        (insertionDiagonalGradeAction C V n g) =
      (insertionDiagonalGradeAction C V (n + 1) g).comp (insertionGradeMap C V n p) := by
  apply TensorProduct.ext'
  intro x v
  simp only [LinearMap.comp_apply, insertionDiagonalGradeAction_tmul, insertionGradeMap_tmul]
  exact congrArg (fun a : symmetricInsertionFraction C (n + 1) => a ⊗ₜ[ℚ] v)
    (Subtype.ext (fractionInsertion_diagonal C n g p x))

/-- The degree-preserving diagonal action on the product of tensor grades. -/
def insertionDiagonalAction : C.carrier →* Module.End ℚ (InsertionModule C V) where
  toFun g := LinearMap.piMap fun n => insertionDiagonalGradeAction C V n g
  map_one' := by
    apply LinearMap.ext
    intro x
    funext n
    exact DFunLike.congr_fun (map_one (insertionDiagonalGradeAction C V n)) (x n)
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext n
    exact DFunLike.congr_fun (map_mul (insertionDiagonalGradeAction C V n) g h) (x n)

@[simp] theorem insertionDiagonalAction_apply (g : C.carrier) (x : InsertionModule C V) (n : ℕ) :
    insertionDiagonalAction C V g x n = insertionDiagonalGradeAction C V n g (x n) := rfl

theorem insertionOperator_diagonal (g : C.carrier) (p : C.Fraction) :
    (insertionOperator C V ((C.fractionUnits g : C.Fraction) * p)).comp
        (insertionDiagonalAction C V g) =
      (insertionDiagonalAction C V g).comp (insertionOperator C V p) := by
  apply LinearMap.ext
  intro x
  funext n
  cases n with
  | zero =>
    change 0 = insertionDiagonalGradeAction C V 0 g 0
    exact (map_zero _).symm
  | succ n => exact DFunLike.congr_fun (insertionGradeMap_diagonal C V n g p) (x n)

/-- Conjugating an insertion operator by the diagonal action multiplies its parameter on the left. -/
theorem insertionDiagonalAction_conj (g : C.carrier) (p : C.Fraction) :
    insertionDiagonalAction C V g * insertionOperator C V p * insertionDiagonalAction C V g⁻¹ =
      insertionOperator C V ((C.fractionUnits g : C.Fraction) * p) := by
  have h := insertionOperator_diagonal C V g p
  change insertionOperator C V ((C.fractionUnits g : C.Fraction) * p) *
    insertionDiagonalAction C V g = insertionDiagonalAction C V g * insertionOperator C V p at h
  rw [← h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

end
end HZFormalization
