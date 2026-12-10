import HZFormalization.InsertionCommutation
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Insertion on the symmetric graded tensor product -/

namespace HZFormalization

open scoped TensorProduct BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

local instance (n : ℕ) : Algebra ℚ (InsertionFraction C n) := inferInstance

local instance (n : ℕ) : Module ℚ (InsertionFraction C n) :=
  (inferInstance : Algebra ℚ (InsertionFraction C n)).toModule

/-- Insertion sends invariant coefficients to invariant coefficients. -/
theorem fractionInsertion_mem_symmetric (n : ℕ) (p : C.Fraction) {x : InsertionFraction C n}
    (hx : x ∈ symmetricInsertionFraction C n) :
    fractionInsertion C n p x ∈ symmetricInsertionFraction C (n + 1) := by
  intro e
  rw [fractionInsertion_apply, map_sum (insertionPermMap C (n + 1) e)]
  apply Fintype.sum_equiv e
  intro i
  have hp : insertionPermMap C (n + 1) e (C.fractionCoordinate (some i) p) =
      C.fractionCoordinate (some (e i)) p :=
    DFunLike.congr_fun
      (groupPowerFractionMap_pointMap C.carrier e.optionCongr.toEmbedding (some i)) p
  have hx' : insertionPermMap C (n + 1) e (insertionOmitMap C i x) =
      insertionOmitMap C (e i) x := by
    let perm := e.optionCongr.toEmbedding
    let perm' := (inducedOmitPerm e i).optionCongr.toEmbedding
    change groupPowerFractionMap C.carrier perm
        (groupPowerFractionMap C.carrier (insertionOmit i) x) =
      groupPowerFractionMap C.carrier (insertionOmit (e i)) x
    calc
      _ = groupPowerFractionMap C.carrier ((insertionOmit i).trans perm) x :=
        (DFunLike.congr_fun (groupPowerFractionMap_trans C.carrier (insertionOmit i) perm) x).symm
      _ = groupPowerFractionMap C.carrier (perm'.trans (insertionOmit (e i))) x :=
        congrArg (fun f => groupPowerFractionMap C.carrier f x) (insertionOmit_trans_perm e i)
      _ = groupPowerFractionMap C.carrier (insertionOmit (e i))
          (groupPowerFractionMap C.carrier perm' x) :=
        DFunLike.congr_fun (groupPowerFractionMap_trans C.carrier perm' (insertionOmit (e i))) x
      _ = _ := congrArg (groupPowerFractionMap C.carrier (insertionOmit (e i))) (hx (inducedOmitPerm e i))
  exact (map_mul (insertionPermMap C (n + 1) e) _ _).trans (congrArg₂ (· * ·) hp hx')

/-- Insertion restricted to the symmetric coefficient spaces of the manuscript. -/
def symmetricFractionInsertion (n : ℕ) (p : C.Fraction) :
    symmetricInsertionFraction C n →ₗ[ℚ] symmetricInsertionFraction C (n + 1) :=
  (((fractionInsertion C n) p).comp (symmetricInsertionFraction C n).val.toLinearMap).codRestrict
    (symmetricInsertionFraction C (n + 1)).toSubmodule
    (fun x => fractionInsertion_mem_symmetric C n p x.property)

@[simp] theorem symmetricFractionInsertion_coe (n : ℕ) (p : C.Fraction)
    (x : symmetricInsertionFraction C n) :
    (symmetricFractionInsertion C n p x : InsertionFraction C (n + 1)) =
      fractionInsertion C n p x := rfl

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- The homogeneous space in degree `n` of Definition 6.10. -/
abbrev InsertionGrade (n : ℕ) := symmetricInsertionFraction C n ⊗[ℚ] V

/-- The ambient product of all the homogeneous spaces. -/
abbrev InsertionModule := ∀ n : ℕ, InsertionGrade C V n

/-- Insertion on a homogeneous component, with identity on the auxiliary vector space. -/
def insertionGradeMap (n : ℕ) (p : C.Fraction) :
    InsertionGrade C V n →ₗ[ℚ] InsertionGrade C V (n + 1) :=
  TensorProduct.map (symmetricFractionInsertion C n p) LinearMap.id

@[simp] theorem insertionGradeMap_tmul (n : ℕ) (p : C.Fraction)
    (x : symmetricInsertionFraction C n) (v : V) :
    insertionGradeMap C V n p (x ⊗ₜ[ℚ] v) = symmetricFractionInsertion C n p x ⊗ₜ[ℚ] v := by
  rw [insertionGradeMap, TensorProduct.map_tmul, LinearMap.id_apply]

/-- Insertion on the graded product shifts each homogeneous component up by one. -/
def insertionOperator (p : C.Fraction) : InsertionModule C V →ₗ[ℚ] InsertionModule C V where
  toFun x
    | 0 => 0
    | n + 1 => insertionGradeMap C V n p (x n)
  map_add' x y := by
    funext n
    cases n with
    | zero => exact (add_zero _).symm
    | succ n => exact map_add _ _ _
  map_smul' q x := by
    funext n
    cases n with
    | zero =>
      change (0 : InsertionGrade C V 0) = q • (0 : InsertionGrade C V 0)
      exact (smul_zero q).symm
    | succ n =>
      change insertionGradeMap C V n p (q • x n) = q • insertionGradeMap C V n p (x n)
      exact (insertionGradeMap C V n p).map_smul q (x n)

@[simp] theorem insertionOperator_zero_degree (p : C.Fraction) (x : InsertionModule C V) :
    insertionOperator C V p x 0 = 0 := rfl

@[simp] theorem insertionOperator_succ_degree (p : C.Fraction) (x : InsertionModule C V) (n : ℕ) :
    insertionOperator C V p x (n + 1) = insertionGradeMap C V n p (x n) := rfl

/-- The product filtration by vanishing in all degrees below the index. -/
def insertionFiltration (r : ℕ) : Submodule ℚ (InsertionModule C V) where
  carrier := {x | ∀ n < r, x n = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy n hn := by rw [Pi.add_apply, hx n hn, hy n hn, add_zero]
  smul_mem' q _ hx n hn := by rw [Pi.smul_apply, hx n hn, smul_zero]

theorem insertionOperator_mem_filtration (p : C.Fraction) {r : ℕ} {x : InsertionModule C V}
    (hx : x ∈ insertionFiltration C V r) :
    insertionOperator C V p x ∈ insertionFiltration C V (r + 1) := by
  intro n hn
  cases n with
  | zero => rfl
  | succ n => rw [insertionOperator_succ_degree, hx n (Nat.lt_of_succ_lt_succ hn), map_zero]

theorem symmetricFractionInsertion_comp_commute (n : ℕ) (p q : C.Fraction) :
    (symmetricFractionInsertion C (n + 1) p).comp (symmetricFractionInsertion C n q) =
      (symmetricFractionInsertion C (n + 1) q).comp (symmetricFractionInsertion C n p) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact fractionInsertion_commute C n p q x

theorem insertionGradeMap_comp_commute (n : ℕ) (p q : C.Fraction) :
    (insertionGradeMap C V (n + 1) p).comp (insertionGradeMap C V n q) =
      (insertionGradeMap C V (n + 1) q).comp (insertionGradeMap C V n p) := by
  unfold insertionGradeMap
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp,
    symmetricFractionInsertion_comp_commute]

/-- Successive insertions commute on the full product of homogeneous spaces. -/
theorem insertionOperator_comp_commute (p q : C.Fraction) :
    (insertionOperator C V p).comp (insertionOperator C V q) =
      (insertionOperator C V q).comp (insertionOperator C V p) := by
  apply LinearMap.ext
  intro x
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      change insertionGradeMap C V 0 p 0 = insertionGradeMap C V 0 q 0
      rw [map_zero, map_zero]
    | succ n => exact DFunLike.congr_fun (insertionGradeMap_comp_commute C V n p q) (x n)

end
end HZFormalization