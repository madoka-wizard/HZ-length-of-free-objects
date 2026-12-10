import HZFormalization.InsertionScalarCoefficients

/-! # Evaluation at the scalar insertion generator -/

namespace HZFormalization

open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 450000

variable (C : OreTowerStage.{0})

local notation "S" => MonoidAlgebra ℚ C.successor.carrier
local notation "U" => InsertionModule C ℚ

attribute [local instance] insertionSuccessorModule

/-- The scalar vector with coefficient one in degree zero. -/
def insertionScalarUnit : U := Pi.single 0 (1 ⊗ₜ[ℚ] 1)

theorem insertionScalarUnit_ne_zero : insertionScalarUnit C ≠ 0 := by
  intro h
  have he := congrArg (fun v : U => insertionScalarCoefficient C 0 (v 0)) h
  have hzero : (1 : InsertionFraction C 0) = 0 := by
    simpa only [insertionScalarUnit, Pi.single_eq_same, insertionScalarCoefficient_tmul, one_smul,
      Subalgebra.coe_one, Pi.zero_apply, (insertionScalarCoefficient C 0).map_zero] using he
  exact one_ne_zero hzero

/-- The scalar evaluation map used in the injectivity argument of Lemma 6.13. -/
def insertionScalarEvaluation : S →ₗ[S] U :=
  (LinearMap.id (R := S) (M := S)).smulRight (insertionScalarUnit C)

@[simp] theorem insertionScalarEvaluation_apply (a : S) :
    insertionScalarEvaluation C a = a • insertionScalarUnit C := rfl

end
end HZFormalization
