import HZFormalization.FilteredAbelianSemidirect
import HZFormalization.SurfaceExponential

/-! # The lowering filtration of the exponential power-series group -/

namespace HZFormalization

noncomputable section

/-- Power series vanishing through the coefficients below degree `n`. -/
def rationalSeriesIdeal (n : ℕ) : Ideal (PowerSeries ℚ) :=
  Ideal.span {(PowerSeries.X : PowerSeries ℚ) ^ n}

theorem mem_rationalSeriesIdeal_iff (n : ℕ) (f : PowerSeries ℚ) :
    f ∈ rationalSeriesIdeal n ↔ ∀ k < n, PowerSeries.coeff k f = 0 := by
  rw [rationalSeriesIdeal, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

theorem rationalSeriesIdeal_antitone : Antitone rationalSeriesIdeal := by
  intro i j hij f hf
  rw [mem_rationalSeriesIdeal_iff] at hf ⊢
  exact fun k hk => hf k (hk.trans_le hij)

def seriesLampFiltration (n : ℕ) : Subgroup (Multiplicative (PowerSeries ℚ)) :=
  (rationalSeriesIdeal n).toAddSubgroup.toSubgroup

theorem seriesLampFiltration_zero : seriesLampFiltration 0 = ⊤ := by
  ext f
  change f.toAdd ∈ rationalSeriesIdeal 0 ↔ True
  rw [mem_rationalSeriesIdeal_iff]
  simp

theorem seriesLampFiltration_step (n : ℕ) (a : Multiplicative ℚ)
    (m : Multiplicative (PowerSeries ℚ)) (hm : m ∈ seriesLampFiltration n) :
    rationalExponentialAction a m * m⁻¹ ∈ seriesLampFiltration (n + 1) := by
  change m.toAdd ∈ rationalSeriesIdeal n at hm
  change PowerSeries.rescale a.toAdd (PowerSeries.exp ℚ) * m.toAdd + -m.toAdd ∈ rationalSeriesIdeal (n + 1)
  have hdiff : PowerSeries.rescale a.toAdd (PowerSeries.exp ℚ) * m.toAdd - m.toAdd =
      (PowerSeries.rescale a.toAdd (PowerSeries.exp ℚ) - 1) * m.toAdd := by rw [sub_mul, one_mul]
  rw [← sub_eq_add_neg, hdiff]
  have hX : PowerSeries.X ∣ PowerSeries.rescale a.toAdd (PowerSeries.exp ℚ) - 1 := by
    apply PowerSeries.X_dvd_iff.mpr
    rw [← rationalLampEvaluation_augmentGenerator, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    apply coeff_rationalLampEvaluation_eq_zero_of_mem a.toAdd (n := 1)
    · rw [pow_one, wreathAugmentationIdeal]
      exact Ideal.subset_span (by simp)
    · omega
  rw [rationalSeriesIdeal, Ideal.mem_span_singleton] at hm ⊢
  obtain ⟨p, hp⟩ := hm
  obtain ⟨q, hq⟩ := hX
  refine ⟨q * p, ?_⟩
  rw [hq, hp, pow_succ']
  ac_rfl

private theorem seriesLampFiltration_separated (f : Multiplicative (PowerSeries ℚ))
    (hf : ∀ n, f ∈ seriesLampFiltration n) : f = 1 := by
  apply Multiplicative.toAdd.injective
  ext n
  change PowerSeries.coeff n f.toAdd = PowerSeries.coeff n (0 : PowerSeries ℚ)
  rw [map_zero]
  exact (mem_rationalSeriesIdeal_iff (n + 1) f.toAdd).mp (hf (n + 1)) n (Nat.lt_succ_self n)

theorem isResiduallyNilpotent_rationalSeriesGroup : IsResiduallyNilpotent RationalSeriesGroup :=
  isResiduallyNilpotent_semidirect_of_filtered rationalExponentialAction seriesLampFiltration
    seriesLampFiltration_zero seriesLampFiltration_step seriesLampFiltration_separated

end
end HZFormalization
