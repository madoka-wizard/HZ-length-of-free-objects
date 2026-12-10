import HZFormalization.InsertionOperator

/-! # Commutation of successive coefficient insertions -/

namespace HZFormalization

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

private theorem insertionOmitMap_point {n : ℕ} (i : Fin (n + 1)) (j : Fin n) (p : C.Fraction) :
    insertionOmitMap C i (C.fractionCoordinate (some j) p) =
      C.fractionCoordinate (some (i.succAbove j)) p :=
  DFunLike.congr_fun (groupPowerFractionMap_pointMap C.carrier (insertionOmit i) (some j)) p

private theorem insertionOmitMap_comp {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (x : InsertionFraction C n) :
    insertionOmitMap C i (insertionOmitMap C j x) =
      groupPowerFractionAlgHom C.carrier ((insertionOmit j).trans (insertionOmit i)) x :=
  (DFunLike.congr_fun (groupPowerFractionMap_trans C.carrier (insertionOmit j) (insertionOmit i)) x).symm

theorem fractionInsertion_twice_apply (n : ℕ) (p q : C.Fraction) (x : InsertionFraction C n) :
    fractionInsertion C (n + 1) p (fractionInsertion C n q x) =
      ∑ ij : Fin (n + 2) × Fin (n + 1),
        (C.fractionCoordinate (some ij.1) p * C.fractionCoordinate (some (ij.1.succAbove ij.2)) q) *
          groupPowerFractionAlgHom C.carrier ((insertionOmit ij.2).trans (insertionOmit ij.1)) x := by
  rw [fractionInsertion_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fractionInsertion_apply, map_sum (insertionOmitMap C i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul (insertionOmitMap C i), insertionOmitMap_point, insertionOmitMap_comp, mul_assoc]

/-- The insertion maps commute in the ambient coefficient spaces. -/
theorem fractionInsertion_commute (n : ℕ) (p q : C.Fraction) (x : InsertionFraction C n) :
    fractionInsertion C (n + 1) p (fractionInsertion C n q x) =
      fractionInsertion C (n + 1) q (fractionInsertion C n p x) := by
  rw [fractionInsertion_twice_apply, fractionInsertion_twice_apply]
  apply Fintype.sum_equiv (doubleOmitSwap n)
  rintro ⟨i, j⟩
  change
    (C.fractionCoordinate (some i) p * C.fractionCoordinate (some (i.succAbove j)) q) *
        groupPowerFractionAlgHom C.carrier ((insertionOmit j).trans (insertionOmit i)) x =
      (C.fractionCoordinate (some (i.succAbove j)) q *
        C.fractionCoordinate (some ((i.succAbove j).succAbove (j.predAbove i))) p) *
        groupPowerFractionAlgHom C.carrier
          ((insertionOmit (j.predAbove i)).trans (insertionOmit (i.succAbove j))) x
  rw [Fin.succAbove_succAbove_predAbove, ← insertionOmit_trans_omit]
  have h : Commute (C.fractionCoordinate (some i) p)
      (C.fractionCoordinate (some (i.succAbove j)) q) :=
    commute_groupPowerFractionPointMap_of_ne C.carrier
      (fun he => Fin.succAbove_ne i j (Option.some.inj he).symm) p q
  rw [h.eq]

end
end HZFormalization
