import HZFormalization.OreAntiInvolution

/-! # A common left denominator for a finite family of Ore fractions -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

variable {R : Type*} [Ring R] [OreSet R⁰]

/-- Multiplication by one numerator clears all denominators in a finite set. -/
theorem exists_common_left_ore_denominator (T : Finset (OreFractionDivisionRing R)) :
    ∃ s : R⁰, ∀ x ∈ T, ∃ r : R, oreFractionNumerator R (s : R) * x = oreFractionNumerator R r := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x T hx ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, r, hr⟩ : ∃ (s : R⁰) (r : R), oreFractionNumerator R (s : R) * x = oreFractionNumerator R r := by
      induction x using OreLocalization.ind with
      | _ a b => exact ⟨b, a, OreLocalization.mul_cancel⟩
    let u := oreDenom (s : R) t
    let v := oreNum (s : R) t
    have he : (u : R) * (s : R) = v * (t : R) := ore_eq (s : R) t
    refine ⟨u * s, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · refine ⟨(u : R) * r, ?_⟩
      change oreFractionNumerator R ((u : R) * (s : R)) * y = _
      rw [map_mul, mul_assoc, hr, map_mul]
    · obtain ⟨a, ha⟩ := ht y hy
      refine ⟨v * a, ?_⟩
      change oreFractionNumerator R ((u : R) * (s : R)) * y = _
      rw [he, map_mul, mul_assoc, ha, map_mul]

/-- A common left denominator for the values of a function on a finite type. -/
theorem exists_common_left_ore_denominator_family {ι : Type*} [Finite ι]
    (x : ι → OreFractionDivisionRing R) :
    ∃ s : R⁰, ∀ i, ∃ r : R, oreFractionNumerator R (s : R) * x i = oreFractionNumerator R r := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := exists_common_left_ore_denominator (R := R) (Finset.univ.image x)
  exact ⟨s, fun i => hs (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩

end HZFormalization
