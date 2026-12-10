import HZFormalization.PartialCoordinateClearing
import HZFormalization.PartialCoordinateRetractions

/-! # Descending finite diagonal linear systems through partial localization -/

namespace HZFormalization

open scoped BigOperators nonZeroDivisors

noncomputable section

private theorem solve_finite_after_clearing {A B R U D : Type*} [Fintype B]
    [Ring R] [Ring U] [Algebra ℚ U] [Ring D] (N : U →+* D) (hN : Function.Injective N)
    (L : R →+* U) (s : U) (F : U →ₗ[ℚ] U)
    (hF : ∀ a : R, ∀ x, F (L a * x) = L a * F x) (hFs : ∀ x, F (x * s) = x)
    (c : A → B → R) (a : A → U) (x : B → D) (z : B → U)
    (hz : ∀ j, x j * N s = N (z j))
    (heq : ∀ i, ∑ j, N (L (c i j)) * x j = N (a i)) :
    ∃ y : B → U, ∀ i, ∑ j, L (c i j) * y j = a i := by
  refine ⟨fun j => F (z j), fun i => ?_⟩
  have hclear : ∑ j, L (c i j) * z j = a i * s := by
    apply hN
    calc
      _ = ∑ j, N (L (c i j)) * N (z j) := by simp only [map_sum, map_mul]
      _ = (∑ j, N (L (c i j)) * x j) * N s := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hz j, mul_assoc]
      _ = _ := by rw [heq i, map_mul]
  calc
    (∑ j, L (c i j) * F (z j)) = F (∑ j, L (c i j) * z j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => (hF (c i j) (z j)).symm
    _ = F (a i * s) := congrArg F hclear
    _ = a i := hFs (a i)

attribute [local instance] groupPowerOreSet

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G]
variable {I : Type*} [DecidableEq I] [Nontrivial I] [OreLocalization.OreSet (MonoidAlgebra ℚ G)⁰]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 650000 in
/-- Finite systems of left diagonal linear equations with numerator right-hand sides
can be solved in the numerator algebra whenever they can be solved in the partial localization. -/
theorem partialCoordinate_solve_finite {A B : Type*} [Fintype B]
    (c : A → B → MonoidAlgebra ℚ G) (a : A → MonoidAlgebra ℚ (I → G))
    (x : B → GroupPowerFraction G I)
    (hx : ∀ j, x j ∈ groupPowerPartialSubalgebra G I)
    (heq : ∀ i, ∑ j, oreFractionNumerator (MonoidAlgebra ℚ (I → G))
        (groupPowerDiagonalGroupAlgebraMap G I (c i j)) * x j =
      oreFractionNumerator (MonoidAlgebra ℚ (I → G)) (a i)) :
    ∃ y : B → MonoidAlgebra ℚ (I → G), ∀ i,
      ∑ j, groupPowerDiagonalGroupAlgebraMap G I (c i j) * y j = a i := by
  classical
  letI : DecidableEq (GroupPowerFraction G I) := Classical.decEq _
  let T : Finset (GroupPowerFraction G I) := Finset.univ.image x
  have hT : ∀ y ∈ T, y ∈ groupPowerPartialSubalgebra G I := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hx j
  obtain ⟨s, hs⟩ := partialCoefficients_exists_common_right_denominator G T hT
  choose z hz using fun j => hs (x j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  obtain ⟨F, hF, hFs⟩ := partial_denominator_has_retraction G s.val s.property
  exact solve_finite_after_clearing (oreFractionNumerator _) oreFractionNumerator_injective
    (groupPowerDiagonalGroupAlgebraMap G I).toRingHom s.val F hF hFs c a x z hz heq

end
end HZFormalization
