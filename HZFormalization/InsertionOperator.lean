import HZFormalization.OreCoordinateMaps
import HZFormalization.InsertionIndices
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # The coefficient spaces and insertion map of Definition 6.10 -/

namespace HZFormalization

open scoped TensorProduct BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

/-- The division ring of fractions on the coordinates at level `n`. -/
abbrev InsertionFraction (n : ℕ) := GroupPowerFraction C.carrier (InsertionIndices n)

local instance (n : ℕ) : Algebra ℚ (InsertionFraction C n) := inferInstance

local instance (n : ℕ) : Module ℚ (InsertionFraction C n) :=
  (inferInstance : Algebra ℚ (InsertionFraction C n)).toModule

local instance : Module ℚ C.Fraction := (inferInstance : Algebra ℚ C.Fraction).toModule

/-- Permute the non-distinguished coordinates. -/
def insertionPermMap (n : ℕ) (e : Equiv.Perm (Fin n)) :
    InsertionFraction C n →ₐ[ℚ] InsertionFraction C n :=
  groupPowerFractionAlgHom C.carrier e.optionCongr.toEmbedding

/-- The coefficient subalgebra fixed under all permutations of the non-distinguished coordinates. -/
def symmetricInsertionFraction (n : ℕ) : Subalgebra ℚ (InsertionFraction C n) where
  carrier := {x | ∀ e, insertionPermMap C n e x = x}
  algebraMap_mem' q _ := AlgHom.commutes _ q
  add_mem' {a b} hx hy e :=
    ((insertionPermMap C n e).toRingHom.map_add a b).trans (congrArg₂ (· + ·) (hx e) (hy e))
  mul_mem' {a b} hx hy e :=
    ((insertionPermMap C n e).toRingHom.map_mul a b).trans (congrArg₂ (· * ·) (hx e) (hy e))

theorem mem_symmetricInsertionFraction {n : ℕ} {x : InsertionFraction C n} :
    x ∈ symmetricInsertionFraction C n ↔ ∀ e, insertionPermMap C n e x = x := Iff.rfl

/-- The map on coefficients obtained by omitting one of the new coordinates. -/
def insertionOmitMap {n : ℕ} (i : Fin (n + 1)) :
    InsertionFraction C n →ₐ[ℚ] InsertionFraction C (n + 1) :=
  groupPowerFractionAlgHom C.carrier (insertionOmit i)

/-- One summand of the insertion operator, linear in the inserted fraction and input coefficient. -/
def insertionSummand (n : ℕ) (i : Fin (n + 1)) :
    C.Fraction →ₗ[ℚ] InsertionFraction C n →ₗ[ℚ] InsertionFraction C (n + 1) :=
  ((LinearMap.mul ℚ (InsertionFraction C (n + 1))).compl₂
    (insertionOmitMap C i).toLinearMap).comp (C.fractionCoordinate (some i)).toLinearMap

@[simp] theorem insertionSummand_apply (n : ℕ) (i : Fin (n + 1)) (p : C.Fraction)
    (x : InsertionFraction C n) :
    insertionSummand C n i p x = C.fractionCoordinate (some i) p * insertionOmitMap C i x :=
  rfl

/-- The coefficient insertion operator on the ambient fraction space. -/
def fractionInsertion (n : ℕ) :
    C.Fraction →ₗ[ℚ] InsertionFraction C n →ₗ[ℚ] InsertionFraction C (n + 1) :=
  ∑ i, insertionSummand C n i

theorem fractionInsertion_apply (n : ℕ) (p : C.Fraction) (x : InsertionFraction C n) :
    fractionInsertion C n p x = ∑ i : Fin (n + 1), C.fractionCoordinate (some i) p * insertionOmitMap C i x := by
  simp only [fractionInsertion, LinearMap.sum_apply, insertionSummand_apply]

end
end HZFormalization
