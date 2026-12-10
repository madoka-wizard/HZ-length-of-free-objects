import HZFormalization.InsertionDiagonalDivision
import HZFormalization.InsertionExponentialAction

/-! # The numerator subspace in degree zero of the insertion filtration -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

/-- The degree-zero coefficients supplied by the numerator group algebra. -/
def insertionBaseNumerator :
    MonoidAlgebra ℚ C.carrier →ₐ[ℚ] symmetricInsertionFraction C 0 :=
  (symmetricInsertionDiagonalFraction C 0).comp
    { oreFractionNumerator (MonoidAlgebra ℚ C.carrier) with
      commutes' := (oreFractionNumerator (MonoidAlgebra ℚ C.carrier)).map_rat_algebraMap }

@[simp] theorem insertionBaseNumerator_of (g : C.carrier) :
    insertionBaseNumerator C (MonoidAlgebra.of ℚ C.carrier g) = symmetricInsertionDiagonal C 0 g :=
  symmetricInsertionDiagonalFraction_unit C 0 g

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- The natural embedding of the degree-zero numerator tensors. -/
def insertionBaseGradeMap : MonoidAlgebra ℚ C.carrier ⊗[ℚ] V →ₗ[ℚ] InsertionGrade C V 0 :=
  TensorProduct.map (insertionBaseNumerator C).toLinearMap LinearMap.id

/-- The degree-zero subspace `P₀`. -/
def insertionBaseGrade : Submodule ℚ (InsertionGrade C V 0) :=
  LinearMap.range (insertionBaseGradeMap C V)

theorem insertionDiagonalGradeAction_mem_base (g : C.carrier) {x : InsertionGrade C V 0}
    (hx : x ∈ insertionBaseGrade C V) :
    insertionDiagonalGradeAction C V 0 g x ∈ insertionBaseGrade C V := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact (insertionBaseGrade C V).zero_mem
  | tmul a v =>
    refine ⟨(MonoidAlgebra.of ℚ C.carrier g * a) ⊗ₜ[ℚ] v, ?_⟩
    simp only [insertionBaseGradeMap, TensorProduct.map_tmul, LinearMap.id_apply,
      insertionDiagonalGradeAction_tmul, AlgHom.toLinearMap_apply, map_mul, insertionBaseNumerator_of]
  | add a b ha hb =>
    rw [map_add, map_add]
    exact (insertionBaseGrade C V).add_mem ha hb

theorem insertionSuccessorAction_mem_base (b : C.successor.carrier) (x : InsertionModule C V)
    (hx : x 0 ∈ insertionBaseGrade C V) :
    (insertionSuccessorAction C V b : Module.End ℚ (InsertionModule C V)) x 0 ∈ insertionBaseGrade C V := by
  rw [insertionSuccessorAction_grade_apply C V b (r := 0) (x := x)
    (fun n hn => (Nat.not_lt_zero n hn).elim)]
  exact insertionDiagonalGradeAction_mem_base C V b.right hx

theorem insertionSuccessorRepresentation_mem_base (a : MonoidAlgebra ℚ C.successor.carrier)
    (x : InsertionModule C V) (hx : x 0 ∈ insertionBaseGrade C V) :
    insertionSuccessorRepresentation C V a x 0 ∈ insertionBaseGrade C V := by
  induction a using MonoidAlgebra.induction_on with
  | hM b =>
    change (MonoidAlgebra.lift ℚ (Module.End ℚ (InsertionModule C V)) C.successor.carrier _)
      (MonoidAlgebra.of ℚ C.successor.carrier b) x 0 ∈ insertionBaseGrade C V
    rw [MonoidAlgebra.lift_of]
    exact insertionSuccessorAction_mem_base C V b x hx
  | hadd a b ha hb =>
    rw [map_add (insertionSuccessorRepresentation C V), LinearMap.add_apply, Pi.add_apply]
    exact (insertionBaseGrade C V).add_mem ha hb
  | hsmul q a ha =>
    rw [map_smul (insertionSuccessorRepresentation C V), LinearMap.smul_apply, Pi.smul_apply]
    exact (insertionBaseGrade C V).smul_mem q ha

local instance insertionBaseModuleInstance :
    Module (MonoidAlgebra ℚ C.successor.carrier) (InsertionModule C V) :=
  insertionSuccessorModule C V

/-- The product submodule with the numerator condition in degree zero. -/
def insertionSuccessorBaseProduct : Submodule (MonoidAlgebra ℚ C.successor.carrier) (InsertionModule C V) where
  carrier := {x | x 0 ∈ insertionBaseGrade C V}
  zero_mem' := (insertionBaseGrade C V).zero_mem
  add_mem' hx hy := (insertionBaseGrade C V).add_mem hx hy
  smul_mem' a x hx := insertionSuccessorRepresentation_mem_base C V a x hx

/-- The submodule in the degree-zero truncation defined by the numerator condition. -/
def insertionSuccessorBaseTruncation :
    Submodule (MonoidAlgebra ℚ C.successor.carrier)
      (InsertionModule C V ⧸ insertionSuccessorFiltration C V 1) :=
  (insertionSuccessorBaseProduct C V).map (insertionSuccessorFiltration C V 1).mkQ

end
end HZFormalization
