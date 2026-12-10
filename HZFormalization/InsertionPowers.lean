import HZFormalization.InsertionOperator
import HZFormalization.InsertionSubsets
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Nat.Factorial.Basic

/-! # The factorial formula for repeated insertion -/

namespace HZFormalization

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

local instance insertionPowersAlgebra (n : ℕ) : Algebra ℚ (InsertionFraction C n) := inferInstance

local instance insertionPowersModule (n : ℕ) : Module ℚ (InsertionFraction C n) :=
  (inferInstance : Algebra ℚ (InsertionFraction C n)).toModule

/-- The product of the inserted fractions at a set of distinct coordinates. -/
def fractionCoordinateProduct (n : ℕ) (p : C.Fraction) (s : Finset (Fin n)) : InsertionFraction C n :=
  s.noncommProd (fun j => C.fractionCoordinate (some j) p)
    (fun _ _ _ _ h => commute_groupPowerFractionPointMap_of_ne C.carrier
      (fun he => h (Option.some.inj he)) p p)

@[simp] theorem fractionCoordinateProduct_empty (n : ℕ) (p : C.Fraction) :
    fractionCoordinateProduct C n p ∅ = 1 := Finset.noncommProd_empty _ _

theorem fractionCoordinateProduct_insert {n : ℕ} (p : C.Fraction)
    {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) :
    fractionCoordinateProduct C n p (insert i s) =
      C.fractionCoordinate (some i) p * fractionCoordinateProduct C n p s :=
  Finset.noncommProd_insert_of_notMem s i _ _ hi

theorem insertionOmitMap_coordinateProduct {n : ℕ} (i : Fin (n + 1)) (p : C.Fraction)
    (s : Finset (Fin n)) :
    insertionOmitMap C i (fractionCoordinateProduct C n p s) =
      fractionCoordinateProduct C (n + 1) p (s.map i.succAboveEmb) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [fractionCoordinateProduct_empty, map_one (insertionOmitMap C i), Finset.map_empty,
      fractionCoordinateProduct_empty]
  | insert j s hj ih =>
    have hj' : i.succAbove j ∉ s.map i.succAboveEmb := by
      intro h
      obtain ⟨k, hk, he⟩ := Finset.mem_map.mp h
      exact hj ((Fin.succAbove_right_injective he) ▸ hk)
    have hp : insertionOmitMap C i (C.fractionCoordinate (some j) p) =
        C.fractionCoordinate (some (i.succAbove j)) p :=
      DFunLike.congr_fun (groupPowerFractionMap_pointMap C.carrier (insertionOmit i) (some j)) p
    rw [fractionCoordinateProduct_insert C p hj, map_mul (insertionOmitMap C i),
      hp, ih, Finset.map_insert]
    exact (fractionCoordinateProduct_insert C p hj').symm

/-- The summand indexed by a subset in the factorial formula. -/
def fractionInsertionSubsetTerm {n d : ℕ} (s : InsertionSubset n d) (p : C.Fraction)
    (x : InsertionFraction C n) : InsertionFraction C (n + d) :=
  fractionCoordinateProduct C (n + d) p s.val *
    groupPowerFractionAlgHom C.carrier (insertionSubsetOmit s) x

private theorem fractionInsertionSubsetTerm_zero {n : ℕ} (s : InsertionSubset n 0)
    (p : C.Fraction) (x : InsertionFraction C n) : fractionInsertionSubsetTerm C s p x = x := by
  unfold fractionInsertionSubsetTerm
  rw [insertionSubset_zero_val s, fractionCoordinateProduct_empty, one_mul, insertionSubsetOmit_zero]
  exact DFunLike.congr_fun (groupPowerFractionMap_refl C.carrier (I := InsertionIndices n)) x

theorem fractionInsertionSubsetTerm_extend {n d : ℕ} (i : Fin (n + d + 1))
    (s : InsertionSubset n d) (p : C.Fraction) (x : InsertionFraction C n) :
    C.fractionCoordinate (some i) p * insertionOmitMap C i (fractionInsertionSubsetTerm C s p x) =
      fractionInsertionSubsetTerm C (insertionSubsetExtend i s) p x := by
  have hc : insertionOmitMap C i (groupPowerFractionAlgHom C.carrier (insertionSubsetOmit s) x) =
      groupPowerFractionAlgHom C.carrier (insertionSubsetOmit (insertionSubsetExtend i s)) x := by
    have h := (DFunLike.congr_fun
      (groupPowerFractionMap_trans C.carrier (insertionSubsetOmit s) (insertionOmit i)) x).symm
    rw [insertionSubsetOmit_extend i s] at h
    exact h
  change _ = fractionCoordinateProduct C _ p (insert i (s.val.map i.succAboveEmb)) * _
  rw [fractionInsertionSubsetTerm, map_mul (insertionOmitMap C i), insertionOmitMap_coordinateProduct,
    hc, fractionCoordinateProduct_insert C p (not_mem_map_succAbove i s.val), mul_assoc]

/-- Apply the coefficient insertion successively across the grades. -/
def fractionInsertionIterate (n : ℕ) (p : C.Fraction) :
    (d : ℕ) → InsertionFraction C n →ₗ[ℚ] InsertionFraction C (n + d)
  | 0 => LinearMap.id
  | d + 1 => (fractionInsertion C (n + d) p).comp (fractionInsertionIterate n p d)

@[simp] theorem fractionInsertionIterate_zero (n : ℕ) (p : C.Fraction) (x : InsertionFraction C n) :
    fractionInsertionIterate C n p 0 x = x := rfl

@[simp] theorem fractionInsertionIterate_succ (n d : ℕ) (p : C.Fraction) (x : InsertionFraction C n) :
    fractionInsertionIterate C n p (d + 1) x =
      fractionInsertion C (n + d) p (fractionInsertionIterate C n p d x) := rfl

/-- The unnormalized factorial formula, valid even before restricting to invariants. -/
theorem fractionInsertionIterate_eq_factorial_smul (n d : ℕ) (p : C.Fraction)
    (x : InsertionFraction C n) :
    fractionInsertionIterate C n p d x =
      (d.factorial : ℚ) • ∑ s : InsertionSubset n d, fractionInsertionSubsetTerm C s p x := by
  induction d with
  | zero =>
    letI : Unique (InsertionSubset n 0) :=
      { default := ⟨∅, rfl⟩
        uniq := fun s => Subtype.ext (insertionSubset_zero_val s) }
    rw [fractionInsertionIterate_zero, Fintype.sum_unique, fractionInsertionSubsetTerm_zero]
    simp
  | succ d ih =>
    rw [fractionInsertionIterate_succ, fractionInsertion_apply, ih]
    calc
      _ = ∑ i : Fin (n + d + 1), (d.factorial : ℚ) •
          ∑ s : InsertionSubset n d, fractionInsertionSubsetTerm C (insertionSubsetExtend i s) p x := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul (insertionOmitMap C i), mul_smul_comm, map_sum (insertionOmitMap C i), Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        exact fractionInsertionSubsetTerm_extend C i s p x
      _ = (d.factorial : ℚ) •
          ∑ i : Fin (n + d + 1), ∑ s : InsertionSubset n d,
            fractionInsertionSubsetTerm C (insertionSubsetExtend i s) p x := by
        let L : Module.End ℚ (InsertionFraction C (n + d + 1)) :=
          (d.factorial : ℚ) • LinearMap.id
        exact (map_sum L (fun i : Fin (n + d + 1) => ∑ s : InsertionSubset n d,
          fractionInsertionSubsetTerm C (insertionSubsetExtend i s) p x) Finset.univ).symm
      _ = _ := by
        have hs := insertionSubset_sum_extend n d (fun s => fractionInsertionSubsetTerm C s p x)
        rw [hs, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.factorial_succ,
          Nat.cast_mul, mul_comm]

/-- Formula (6.5) on coefficients, with the factorial divided out. -/
theorem fractionInsertionIterate_factorial_formula (n d : ℕ) (p : C.Fraction)
    (x : InsertionFraction C n) :
    (↑d.factorial : ℚ)⁻¹ • fractionInsertionIterate C n p d x =
      ∑ s : InsertionSubset n d, fractionInsertionSubsetTerm C s p x := by
  rw [fractionInsertionIterate_eq_factorial_smul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_smul]

end
end HZFormalization
