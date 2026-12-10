import HZFormalization.PartialCoordinateLocalization

/-! # Common right denominators in the proper-coordinate localization -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization MulOpposite

noncomputable section

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

attribute [local instance] groupPowerOreSet partialCoordinateOreSet

private theorem common_right_denominator {R D : Type*} [Ring R] [Ring D]
    (S : Submonoid R) (F : R →+* D)
    (hOre : ∀ (r : R) (s : S), ∃ (t : S) (a : R), r * t = (s : R) * a)
    (T : Finset D) (hT : ∀ x ∈ T, ∃ (s : S) (r : R), x * F (s : R) = F r) :
    ∃ s : S, ∀ x ∈ T, ∃ r : R, x * F (s : R) = F r := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | insert x T hx ih =>
    obtain ⟨s, r, hr⟩ := hT x (Finset.mem_insert_self _ _)
    obtain ⟨t, ht⟩ := ih (fun y hy => hT y (Finset.mem_insert_of_mem hy))
    obtain ⟨u, a, h⟩ := hOre s.val t
    refine ⟨s * u, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · refine ⟨r * u, ?_⟩
      change y * F (s.val * u.val) = F (r * u.val)
      rw [map_mul, ← mul_assoc, hr, map_mul]
    · obtain ⟨b, hb⟩ := ht y hy
      refine ⟨b * a, ?_⟩
      change y * F (s.val * u.val) = F (b * a)
      rw [h, map_mul, ← mul_assoc, hb, map_mul]

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G]
variable {I : Type*}

theorem partialCoordinateDenominators_right_condition (r : MonoidAlgebra ℚ (I → G))
    (s : partialCoordinateDenominators G I) :
    ∃ (t : partialCoordinateDenominators G I) (a : MonoidAlgebra ℚ (I → G)),
      r * t = (s : MonoidAlgebra ℚ (I → G)) * a := by
  letI := Classical.choice (partialCoordinateDenominators_rightOre G I)
  let b : (partialCoordinateDenominators G I).op := ⟨op s.val, s.property⟩
  let t := oreDenom (op r) b
  let a := oreNum (op r) b
  refine ⟨⟨unop t.val, t.property⟩, unop a, ?_⟩
  exact congrArg unop (ore_eq (op r) b)

variable [DecidableEq I] [Nontrivial I] [OreSet (MonoidAlgebra ℚ G)⁰]

/-- Every element of the partial algebra has a right denominator in the designated set. -/
theorem partialCoefficient_exists_right_denominator (x : GroupPowerFraction G I)
    (hx : x ∈ groupPowerPartialSubalgebra G I) :
    ∃ (s : partialCoordinateDenominators G I) (r : MonoidAlgebra ℚ (I → G)),
      x * oreFractionNumerator _ (s : MonoidAlgebra ℚ (I → G)) = oreFractionNumerator _ r := by
  rw [← partialCoordinateLocalization_range_eq G I] at hx
  obtain ⟨y, rfl⟩ := hx
  induction y using OreLocalization.ind with
  | _ r s =>
    obtain ⟨t, a, h⟩ := partialCoordinateDenominators_right_condition G r s
    refine ⟨t, a, ?_⟩
    let F := oreFractionNumerator (MonoidAlgebra ℚ (I → G))
    change partialCoordinateLocalizationToFull G I (r /ₒ s) * F t = F a
    have hn : F s ≠ 0 := fun hz =>
      (mem_nonZeroDivisors_iff_ne_zero.mp (partialCoordinateDenominators_le_nonZeroDivisors G I s.property))
        (oreFractionNumerator_injective (hz.trans (map_zero F).symm))
    rw [partialCoordinateLocalizationToFull_oreDiv]
    change (F s)⁻¹ * F r * F t = F a
    rw [mul_assoc, ← map_mul F, h, map_mul F, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- A finite collection of partial-coordinate fractions admits one common right denominator. -/
theorem partialCoefficients_exists_common_right_denominator (T : Finset (GroupPowerFraction G I))
    (hT : ∀ x ∈ T, x ∈ groupPowerPartialSubalgebra G I) :
    ∃ s : partialCoordinateDenominators G I, ∀ x ∈ T, ∃ r : MonoidAlgebra ℚ (I → G),
      x * oreFractionNumerator _ (s : MonoidAlgebra ℚ (I → G)) = oreFractionNumerator _ r :=
  common_right_denominator (partialCoordinateDenominators G I) (oreFractionNumerator _)
    (partialCoordinateDenominators_right_condition G) T
    (fun x hx => partialCoefficient_exists_right_denominator G x (hT x hx))

end
end HZFormalization
