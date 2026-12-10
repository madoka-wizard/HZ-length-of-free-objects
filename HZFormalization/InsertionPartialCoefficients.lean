import HZFormalization.PartialCoordinateFractions
import HZFormalization.InsertionPowersGraded
import HZFormalization.InsertionDiagonalGrading

/-! # Insertion powers land in the proper-coordinate coefficient subalgebra -/

namespace HZFormalization

noncomputable section

open scoped BigOperators

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

/-- The proper-coordinate coefficient subalgebra within the symmetric grade. -/
def insertionPartialCoefficientAlgebra (n : ℕ) : Subalgebra ℚ (symmetricInsertionFraction C n) :=
  (groupPowerPartialSubalgebra C.carrier (InsertionIndices n)).comap
    (symmetricInsertionFraction C n).val

private theorem insertionSubsetOmit_not_surjective {n d : ℕ} (s : InsertionSubset n d) (hd : 0 < d) :
    ¬ Function.Surjective (insertionSubsetOmit s) := by
  have hc : 0 < s.val.card := s.property.symm ▸ hd
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
  intro h
  obtain ⟨(_ | j), hj⟩ := h (some i)
  · cases hj
  · have hmem : insertionSubsetComplement s j ∈ s.valᶜ :=
      Finset.orderEmbOfFin_mem _ _ j
    exact (Finset.mem_compl.mp hmem) ((Option.some.inj hj).symm ▸ hi)

theorem fractionCoordinateProduct_mem_partial (n : ℕ) (p : C.Fraction) (s : Finset (Fin n))
    [Nontrivial (InsertionIndices n)] :
    fractionCoordinateProduct C n p s ∈ groupPowerPartialSubalgebra C.carrier (InsertionIndices n) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [fractionCoordinateProduct_empty]
    exact (groupPowerPartialSubalgebra C.carrier (InsertionIndices n)).one_mem
  | insert i s hi ih =>
    rw [fractionCoordinateProduct_insert C p hi]
    exact (groupPowerPartialSubalgebra C.carrier (InsertionIndices n)).mul_mem
      (groupPowerPartialSubalgebra_point_mem C.carrier (some i) p) ih

theorem fractionInsertionSubsetTerm_mem_partial {n d : ℕ} (s : InsertionSubset n d)
    (p : C.Fraction) (x : InsertionFraction C n) (hd : 0 < d) :
    fractionInsertionSubsetTerm C s p x ∈ groupPowerPartialSubalgebra C.carrier (InsertionIndices (n + d)) := by
  letI : Nonempty (Fin (n + d)) := ⟨⟨0, by omega⟩⟩
  exact (groupPowerPartialSubalgebra C.carrier (InsertionIndices (n + d))).mul_mem
    (fractionCoordinateProduct_mem_partial C (n + d) p s.val)
    (groupPowerPartialSubalgebra_map_mem C.carrier (insertionSubsetOmit s)
      (insertionSubsetOmit_not_surjective s hd) x)

/-- A positive power of insertion takes arbitrary coefficients into the partial-coordinate algebra. -/
theorem fractionInsertionIterate_mem_partial (n d : ℕ) (p : C.Fraction) (x : InsertionFraction C n)
    (hd : 0 < d) :
    fractionInsertionIterate C n p d x ∈ groupPowerPartialSubalgebra C.carrier (InsertionIndices (n + d)) := by
  rw [fractionInsertionIterate_eq_factorial_smul]
  let K := groupPowerPartialSubalgebra C.carrier (InsertionIndices (n + d))
  exact K.smul_mem (K.toSubmodule.sum_mem (fun s _ => fractionInsertionSubsetTerm_mem_partial C s p x hd)) _

theorem symmetricFractionInsertionIterate_mem_partial (n d : ℕ) (p : C.Fraction)
    (x : symmetricInsertionFraction C n) (hd : 0 < d) :
    symmetricFractionInsertionIterate C n p d x ∈ insertionPartialCoefficientAlgebra C (n + d) := by
  change (symmetricFractionInsertionIterate C n p d x : InsertionFraction C (n + d)) ∈
    groupPowerPartialSubalgebra C.carrier (InsertionIndices (n + d))
  rw [symmetricFractionInsertionIterate_coe]
  exact fractionInsertionIterate_mem_partial C n d p x hd

theorem symmetricInsertionDiagonal_mem_partial (n : ℕ) (g : C.carrier) (hn : 0 < n) :
    symmetricInsertionDiagonal C n g ∈ insertionPartialCoefficientAlgebra C n := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact groupPowerPartialSubalgebra_unit_mem C.carrier (fun _ => g)

end
end HZFormalization
