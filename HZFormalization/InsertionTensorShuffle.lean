import HZFormalization.CoordinateFractionTensor
import HZFormalization.InsertionDistinguishedShuffle
import HZFormalization.InsertionPowers

/-! # Comparing the factorial formula with the tensor symbol shuffles -/

namespace HZFormalization

open scoped TensorProduct BigOperators nonZeroDivisors

noncomputable section

attribute [local instance] OreTowerStage.oreSet

set_option maxHeartbeats 550000

variable (C : OreTowerStage.{0})

private theorem map_coordinate_noncommProd {d m : ℕ} (e : Fin d ↪ Fin m) (p : C.Fraction)
    (t : Finset (Fin d)) :
    groupPowerFractionMap C.carrier (positiveCoordinateEmbedding e)
      (t.noncommProd (fun i => C.fractionCoordinate i p)
        (fun _ _ _ _ h => commute_groupPowerFractionPointMap_of_ne C.carrier h p p)) =
    fractionCoordinateProduct C m p (t.map e) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, map_one, Finset.map_empty, fractionCoordinateProduct_empty]
  | insert i t hi ih =>
    have hni : e i ∉ t.map e := by
      simpa only [Finset.mem_map, e.injective.eq_iff, exists_eq_right] using hi
    have hpoint : groupPowerFractionMap C.carrier (positiveCoordinateEmbedding e) (C.fractionCoordinate i p) =
        C.fractionCoordinate (some (e i)) p :=
      DFunLike.congr_fun (groupPowerFractionMap_pointMap C.carrier (positiveCoordinateEmbedding e) i) p
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, map_mul, hpoint, ih, Finset.map_insert,
      fractionCoordinateProduct_insert C p hni]

private theorem insertionSubsetInclude_map_univ {n d : ℕ} (s : InsertionSubset n d) :
    Finset.univ.map (insertionSubsetInclude s) = s.val := by
  ext i
  rw [Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  change i ∈ Set.range (s.val.orderEmbOfFin s.property) ↔ i ∈ s.val
  rw [Finset.range_orderEmbOfFin]
  rfl

theorem fractionCoordinateProduct_eq_tensor {n d : ℕ} (s : InsertionSubset n d) (p : C.Fraction) :
    fractionCoordinateProduct C (n + d) p s.val =
      groupPowerFractionMap C.carrier (positiveCoordinateEmbedding (insertionSubsetInclude s))
        (coordinateFractionTensor C.carrier d (PiTensorProduct.tprod ℚ (fun _ : Fin d => p))) := by
  rw [coordinateFractionTensor_tprod, coordinateFractionMultilinear_noncommProd]
  change fractionCoordinateProduct C (n + d) p s.val =
    groupPowerFractionMap C.carrier (positiveCoordinateEmbedding (insertionSubsetInclude s))
      (Finset.univ.noncommProd (fun i => C.fractionCoordinate i p) _)
  rw [map_coordinate_noncommProd, insertionSubsetInclude_map_univ]

/-- The normalized insertion power on coefficients is precisely the distinguished shuffle of the lamp symbol. -/
theorem fractionInsertionIterate_eq_tensorShuffle (n d : ℕ) (p : C.Fraction) (x : InsertionFraction C n) :
    (↑d.factorial : ℚ)⁻¹ • fractionInsertionIterate C n p d x =
      insertionDistinguishedShuffle C.carrier
        (coordinateFractionTensor C.carrier d (PiTensorProduct.tprod ℚ (fun _ : Fin d => p))) x := by
  rw [fractionInsertionIterate_factorial_formula, insertionDistinguishedShuffle]
  apply Finset.sum_congr rfl
  intro s _
  rw [fractionInsertionSubsetTerm, fractionCoordinateProduct_eq_tensor]
  rfl

end
end HZFormalization
