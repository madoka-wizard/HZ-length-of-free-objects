import HZFormalization.InsertionExponentialAction

/-! # Naturality in the auxiliary rational vector space -/

namespace HZFormalization

open scoped TensorProduct BigOperators

noncomputable section

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

variable (C : OreTowerStage.{0})
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

local notation "S" => MonoidAlgebra ℚ C.successor.carrier

/-- Apply an auxiliary linear map in each grade. -/
def insertionChangeVectorSpace (f : V →ₗ[ℚ] W) : InsertionModule C V →ₗ[ℚ] InsertionModule C W :=
  LinearMap.pi fun n => (TensorProduct.map LinearMap.id f).comp (LinearMap.proj n)

@[simp] theorem insertionChangeVectorSpace_apply (f : V →ₗ[ℚ] W) (x : InsertionModule C V) (n : ℕ) :
    insertionChangeVectorSpace C f x n = TensorProduct.map LinearMap.id f (x n) := rfl

theorem insertionChangeVectorSpace_diagonal (f : V →ₗ[ℚ] W) (g : C.carrier) (x : InsertionModule C V) :
    insertionChangeVectorSpace C f (insertionDiagonalAction C V g x) =
      insertionDiagonalAction C W g (insertionChangeVectorSpace C f x) := by
  funext n
  simp only [insertionChangeVectorSpace_apply, insertionDiagonalAction_apply]
  generalize x n = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a v => simp only [insertionDiagonalGradeAction_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem insertionChangeVectorSpace_operator (f : V →ₗ[ℚ] W) (p : C.Fraction) (x : InsertionModule C V) :
    insertionChangeVectorSpace C f (insertionOperator C V p x) =
      insertionOperator C W p (insertionChangeVectorSpace C f x) := by
  funext n
  cases n with
  | zero => simp only [insertionChangeVectorSpace_apply, insertionOperator_zero_degree, map_zero]
  | succ n =>
    simp only [insertionChangeVectorSpace_apply, insertionOperator_succ_degree]
    generalize x n = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a v => simp only [insertionGradeMap_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    | add a b ha hb => simp only [map_add, ha, hb]

theorem insertionChangeVectorSpace_operator_pow (f : V →ₗ[ℚ] W) (p : C.Fraction)
    (x : InsertionModule C V) (d : ℕ) :
    insertionChangeVectorSpace C f ((insertionOperator C V p ^ d) x) =
      (insertionOperator C W p ^ d) (insertionChangeVectorSpace C f x) := by
  induction d with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ d ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      insertionChangeVectorSpace_operator, ih]

theorem insertionChangeVectorSpace_exp (f : V →ₗ[ℚ] W) (p : Multiplicative C.Fraction)
    (x : InsertionModule C V) :
    insertionChangeVectorSpace C f (insertionExpAction C V p x) =
      insertionExpAction C W p (insertionChangeVectorSpace C f x) := by
  funext n
  change TensorProduct.map LinearMap.id f
      (GradedExponential.exp (InsertionGrade C V) (insertionOperator C V p.toAdd) x n) =
    GradedExponential.exp (InsertionGrade C W) (insertionOperator C W p.toAdd)
      (insertionChangeVectorSpace C f x) n
  rw [GradedExponential.exp_apply, GradedExponential.exp_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul]
  exact congrArg ((d.factorial : ℚ)⁻¹ • ·) (congrFun
    (insertionChangeVectorSpace_operator_pow C f p.toAdd x d) n)

attribute [local instance] insertionSuccessorModule

/-- Change the auxiliary space by a map linear over the successor group algebra. -/
def insertionChangeVectorSpaceLinear (f : V →ₗ[ℚ] W) :
    InsertionModule C V →ₗ[S] InsertionModule C W where
  toFun := insertionChangeVectorSpace C f
  map_add' := (insertionChangeVectorSpace C f).map_add
  map_smul' a x := by
    change insertionChangeVectorSpace C f (insertionSuccessorRepresentation C V a x) =
      insertionSuccessorRepresentation C W a (insertionChangeVectorSpace C f x)
    induction a using MonoidAlgebra.induction_on with
    | hM b =>
      rw [insertionSuccessorRepresentation, insertionSuccessorRepresentation,
        MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
      change insertionChangeVectorSpace C f
          (insertionExpAction C V b.left (insertionDiagonalAction C V b.right x)) =
        insertionExpAction C W b.left (insertionDiagonalAction C W b.right (insertionChangeVectorSpace C f x))
      rw [insertionChangeVectorSpace_exp, insertionChangeVectorSpace_diagonal]
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsmul q a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end
end HZFormalization
