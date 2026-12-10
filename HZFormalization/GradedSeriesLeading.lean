import HZFormalization.GradedSeriesEvaluation
import Mathlib.RingTheory.PowerSeries.Exp

/-! # Leading terms of formal series evaluated on graded products -/

namespace HZFormalization.GradedExponential

noncomputable section

variable (M : ℕ → Type*) [∀ n, AddCommGroup (M n)] [∀ n, Module ℚ (M n)]
variable (T : Module.End ℚ (∀ n, M n))

/-- The formal and operator exponentials coincide under graded evaluation. -/
theorem series_rescale_exp (u : ℚ) :
    series M T (PowerSeries.rescale u (PowerSeries.exp ℚ)) = exp M (u • T) := by
  apply LinearMap.ext
  intro x
  funext i
  rw [exp_apply, series_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow, LinearMap.smul_apply, Pi.smul_apply, smul_smul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [one_div, mul_comm]

/-- If every power of the operator applied to a vector is nonzero in its first
possible degree, evaluating formal series on that vector is injective. -/
theorem series_apply_injective_of_nonzero_leading (hT : Raises M T) (x : ∀ n, M n)
    (hx : ∀ i : ℕ, ((T ^ i) x) i ≠ 0) :
    Function.Injective fun F : PowerSeries ℚ => seriesEvaluation M T hT F x := by
  intro F G h
  by_contra hne
  have hex : ∃ i : ℕ, PowerSeries.coeff i (F - G) ≠ 0 := by
    by_contra! hz
    exact sub_ne_zero.mpr hne (PowerSeries.ext fun i => by simpa only [map_zero] using hz i)
  let i := Nat.find hex
  have hi : PowerSeries.coeff i (F - G) ≠ 0 := Nat.find_spec hex
  have hz : series M T (F - G) x = 0 := by
    change seriesEvaluation M T hT (F - G) x = 0
    change seriesEvaluation M T hT F x = seriesEvaluation M T hT G x at h
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  have hzi := congrFun hz i
  rw [series_apply, Finset.sum_eq_single i] at hzi
  · exact (smul_ne_zero hi (hx i)) hzi
  · intro j hj hji
    have hj' : j < i := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hji
    rw [not_not.mp (Nat.find_min hex hj'), zero_smul]
  · simp

end
end HZFormalization.GradedExponential
