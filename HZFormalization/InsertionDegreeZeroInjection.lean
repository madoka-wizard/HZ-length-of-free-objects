import HZFormalization.InsertionPowersGraded
import HZFormalization.InsertionExponentialAction
import HZFormalization.GradedExponentialLeading
import Mathlib.RingTheory.Flat.Basic

/-! # Nonzero leading coefficients under insertion of the unit -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors

noncomputable section

set_option synthInstance.maxHeartbeats 70000
set_option maxHeartbeats 200000
attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

private theorem fractionCoordinateProduct_one (n : ℕ) (s : Finset (Fin n)) :
    fractionCoordinateProduct C n (1 : C.Fraction) s = 1 := by
  induction s using Finset.induction_on with
  | empty => exact fractionCoordinateProduct_empty C n 1
  | insert i s hi ih => rw [fractionCoordinateProduct_insert C 1 hi, map_one, ih, one_mul]

private theorem symmetricFractionInsertionIterate_zero_injective (d : ℕ) :
    Function.Injective (symmetricFractionInsertionIterate C 0 1 d) := by
  letI : Unique (InsertionSubset 0 d) :=
    { default := ⟨Finset.univ, by simp⟩
      uniq := fun s => Subtype.ext (s.val.eq_univ_of_card (by simp [s.property])) }
  intro x y hxy
  have h : (symmetricFractionInsertionIterate C 0 1 d x : InsertionFraction C (0 + d)) =
      (symmetricFractionInsertionIterate C 0 1 d y : InsertionFraction C (0 + d)) :=
    congrArg Subtype.val hxy
  rw [symmetricFractionInsertionIterate_coe, symmetricFractionInsertionIterate_coe,
    fractionInsertionIterate_eq_factorial_smul, fractionInsertionIterate_eq_factorial_smul] at h
  simp only [Fintype.sum_unique, fractionInsertionSubsetTerm, fractionCoordinateProduct_one, one_mul] at h
  have hf : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have he := (smul_right_injective (M := InsertionFraction C (0 + d)) hf) h
  exact Subtype.ext ((groupPowerFractionAlgHom C.carrier (insertionSubsetOmit (default : InsertionSubset 0 d))).injective he)

variable (V : Type) [AddCommGroup V] [Module ℚ V]

/-- The iterated insertion of the unit is injective on degree zero. -/
theorem insertionGradeIterate_zero_injective (d : ℕ) :
    Function.Injective (insertionGradeIterate C V 0 1 d) := by
  change Function.Injective ((symmetricFractionInsertionIterate C 0 1 d).rTensor V)
  exact Module.Flat.rTensor_preserves_injective_linearMap _
    (symmetricFractionInsertionIterate_zero_injective C d)

/-- The leading coordinate of the difference of the lamp action and the identity
detects every nonzero degree-zero input. -/
theorem insertionExpAction_unit_sub_id_pow_not_mem (d : ℕ) (x : InsertionModule C V) (hx : x 0 ≠ 0) :
    (((insertionExpAction C V (Multiplicative.ofAdd (1 : C.Fraction)) - LinearMap.id :
      Module.End ℚ (InsertionModule C V)) ^ d) x) ∉ insertionFiltration C V (d + 1) := by
  intro h
  have hzero := h d (Nat.lt_succ_self d)
  change (((GradedExponential.exp (InsertionGrade C V) (insertionOperator C V 1) - LinearMap.id :
    Module.End ℚ (InsertionModule C V)) ^ d) x) d = 0 at hzero
  rw [GradedExponential.exp_sub_id_pow_apply_degree _ (insertionOperator_raises C V 1)] at hzero
  have hd := insertionOperator_pow_apply_add C V 0 d 1 x
  have hcoord (i : ℕ) (hi : i = d) : ((insertionOperator C V 1 ^ d) x) i = 0 := by
    subst i
    exact hzero
  have hdeg : insertionGradeIterate C V 0 1 d (x 0) = 0 := by
    rw [← hd]
    exact hcoord (0 + d) (Nat.zero_add d)
  exact hx ((insertionGradeIterate_zero_injective C V d)
    (hdeg.trans (map_zero (insertionGradeIterate C V 0 1 d)).symm))

end
end HZFormalization
