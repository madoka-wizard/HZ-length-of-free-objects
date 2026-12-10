import HZFormalization.CyclicSeriesProductFiltration
import HZFormalization.InsertionSuccessorLifting

/-! # Depth lifting by induction in the rational Ore tower -/

namespace HZFormalization

open scoped Ordinal

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule successorIntersectionModule

/-- Corollary 6.15 throughout the rational Ore tower, once the numerator intersections
have the projectivity and countability required in Proposition 6.14. -/
theorem rationalOreTower_vectorLiftProperty_of_numeratorIntersections
    {G E : Type} [Group G] [Group E] {η : G →* E} (hη : IsHZMap η) (ζ : G →* Multiplicative ℤ)
    (hgrades : ∀ (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V],
      Countable V → ∀ n : ℕ,
      let P : Submodule (OreTowerGroupAlgebra C.successor)
          (InsertionModule C V ⧸ insertionSuccessorFiltration C V (n + 1)) :=
        insertionTruncationNumerator C V n ⊓ insertionTruncationKernel C V n
      Module.Projective (OreTowerGroupAlgebra C) P ∧ CountablyGeneratedModule (OreTowerGroupAlgebra C) P)
    (k : ℕ) : OreTowerVectorLiftProperty (rationalOreTower k) (rationalOreTowerCyclicInclusion k) η ζ
      ((ω : Ordinal.{v}) ^ (↑(k + 1) : Ordinal.{v})) := by
  induction k with
  | zero =>
    simpa only [rationalOreTower, rationalOreTowerCyclicInclusion, Nat.zero_add, Nat.cast_one,
      Ordinal.opow_one] using
      (cyclicBase_vectorLiftProperty (MonoidHom.id (Multiplicative ℤ)) hη ζ :
        OreTowerVectorLiftProperty OreTowerStage.cyclicBase (MonoidHom.id (Multiplicative ℤ)) η ζ
          (Ordinal.omega0 : Ordinal.{v}))
  | succ k ih =>
    have h := oreTowerVectorLiftProperty_insertionSuccessor (rationalOreTower k)
      ((ω : Ordinal.{v}) ^ (↑(k + 1) : Ordinal.{v})) ih (hgrades (rationalOreTower k))
    rw [← Ordinal.opow_succ, ← Ordinal.natCast_succ (k + 1)] at h
    exact h

end
end HZFormalization
