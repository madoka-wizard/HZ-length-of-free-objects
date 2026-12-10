import HZFormalization.InsertionOperator

/-! # Diagonal group action on the insertion coefficient spaces -/

namespace HZFormalization

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

attribute [local instance] OreTowerStage.oreSet groupPowerOreSet

variable (C : OreTowerStage.{0})

/-- The diagonal group unit acting on the coefficient division ring. -/
def insertionDiagonal (n : ℕ) : C.carrier →* (InsertionFraction C n)ˣ :=
  (groupAlgebraOreUnit (InsertionIndices n → C.carrier)).comp
    { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }

private theorem coordinateExtend_equiv_const {I : Type*} (e : Equiv.Perm I) (g : C.carrier) :
    coordinateExtend e.toEmbedding (fun _ => g) = fun _ => g := by
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  exact coordinateExtend_apply e.toEmbedding (fun _ => g) i

theorem insertionDiagonal_mem_symmetric (n : ℕ) (g : C.carrier) :
    (insertionDiagonal C n g : InsertionFraction C n) ∈ symmetricInsertionFraction C n := by
  intro e
  have h := congrArg Units.val
    (groupPowerFractionMap_unit C.carrier e.optionCongr.toEmbedding (fun _ => g))
  exact h.trans (congrArg (fun x => (groupAlgebraOreUnit (InsertionIndices n → C.carrier) x :
    InsertionFraction C n)) (coordinateExtend_equiv_const C e.optionCongr g))

private theorem split_diagonal_tuple {n : ℕ} (i : Fin (n + 1)) (g : C.carrier) :
    Pi.mulSingle (some i) g * coordinateExtend (insertionOmit i) (fun _ => g) = fun _ => g := by
  funext j
  change Pi.mulSingle (M := fun _ : InsertionIndices (n + 1) => C.carrier) (some i) g j *
    coordinateExtend (insertionOmit i) (fun _ => g) j = g
  cases j with
  | none =>
    rw [Pi.mulSingle_eq_of_ne (by simp), one_mul]
    exact coordinateExtend_apply (insertionOmit i) (fun _ => g) none
  | some j =>
    by_cases h : j = i
    · subst j
      rw [Pi.mulSingle_eq_same, coordinateExtend_apply_of_not_mem _ _ (insertionOmit_missing i), mul_one]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      rw [Pi.mulSingle_eq_of_ne (fun he => Fin.succAbove_ne i k (Option.some.inj he)), one_mul]
      exact coordinateExtend_apply (insertionOmit i) (fun _ => g) (some k)

theorem insertionDiagonal_split {n : ℕ} (i : Fin (n + 1)) (g : C.carrier) :
    C.fractionCoordinate (some i) (C.fractionUnits g : C.Fraction) *
        insertionOmitMap C i (insertionDiagonal C n g : InsertionFraction C n) =
      (insertionDiagonal C (n + 1) g : InsertionFraction C (n + 1)) := by
  have hp := congrArg Units.val (groupPowerFractionPointMap_unit C.carrier (some i)
    g : _ = groupAlgebraOreUnit (InsertionIndices (n + 1) → C.carrier) (Pi.mulSingle (some i) g))
  have hg := congrArg Units.val (groupPowerFractionMap_unit C.carrier (insertionOmit i) (fun _ => g))
  have hsplit := congrArg
    (fun x => (groupAlgebraOreUnit (InsertionIndices (n + 1) → C.carrier) x :
      InsertionFraction C (n + 1))) (split_diagonal_tuple C i g)
  exact (congrArg₂ (· * ·) hp hg).trans
    ((congrArg Units.val ((groupAlgebraOreUnit (InsertionIndices (n + 1) → C.carrier)).map_mul _ _)).symm.trans
      hsplit)

/-- Equivariance in the form `λ_(g p) (g x) = g λ_p(x)` on ambient coefficients. -/
theorem fractionInsertion_diagonal (n : ℕ) (g : C.carrier) (p : C.Fraction)
    (x : InsertionFraction C n) :
    fractionInsertion C n ((C.fractionUnits g : C.Fraction) * p)
        ((insertionDiagonal C n g : InsertionFraction C n) * x) =
      (insertionDiagonal C (n + 1) g : InsertionFraction C (n + 1)) * fractionInsertion C n p x := by
  rw [fractionInsertion_apply, fractionInsertion_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let P := C.fractionCoordinate (some i)
  let O := insertionOmitMap C i
  let g₀ := (C.fractionUnits g : C.Fraction)
  let g₁ := (insertionDiagonal C n g : InsertionFraction C n)
  let g₂ := (insertionDiagonal C (n + 1) g : InsertionFraction C (n + 1))
  change P (g₀ * p) * O (g₁ * x) = g₂ * (P p * O x)
  have hc : Commute (P p) (O g₁) :=
    commute_groupPowerFractionPointMap_map C.carrier (insertionOmit i) (insertionOmit_missing i) p g₁
  have hs : P g₀ * O g₁ = g₂ := insertionDiagonal_split C i g
  rw [map_mul P, map_mul O, ← hs]
  calc
    (P g₀ * P p) * (O g₁ * O x) = P g₀ * ((P p * O g₁) * O x) := by simp only [mul_assoc]
    _ = (P g₀ * O g₁) * (P p * O x) := by rw [hc.eq]; simp only [mul_assoc]

end
end HZFormalization
