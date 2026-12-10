import HZFormalization.SurfaceSeriesCompletion
import HZFormalization.SurfaceSequence

/-! # Separation of prescribed lamp coefficients in rational formal series -/

namespace HZFormalization

noncomputable section

variable {G : Type*} [Group G]

/-- The rational series representation induced by the integral wreath-product map. -/
def surfaceSeriesMap (f : G →* IntegralWreath) (u c : ℚ) : Completion G →* RationalSeriesGroup :=
  (completionWreathToRationalSeries u c).comp (completionMap f)

@[simp] theorem surfaceSeriesMap_unit (f : G →* IntegralWreath) (u c : ℚ) (g : G) :
    surfaceSeriesMap f u c (completionUnit G g) = wreathToRationalSeries u c (f g) := by
  simp [surfaceSeriesMap]

private theorem completionProjection_map_of_projection_eq (f : G →* IntegralWreath)
    {r : Completion G} {g : G} {n : ℕ}
    (h : completionProjection G n r = completionProjection G n (completionUnit G g)) :
    completionProjection IntegralWreath n (completionUnit IntegralWreath (f g)) =
      completionProjection IntegralWreath n (completionMap f r) := by
  rw [← completionMap_unit, completionProjection_map, completionProjection_map, h]

/-- The first element of a surface approximation is a pure lamp in the series model. -/
theorem surfaceSeriesMap_right_eq_one_of_approximation {f : G →* IntegralWreath} {x y : G}
    {n : ℕ} (A : SurfaceApproximation f x y n) {r : Completion G} (u c : ℚ)
    (h : completionProjection G (n + 2) r =
      completionProjection G (n + 2) (completionUnit G A.first)) : (surfaceSeriesMap f u c r).right = 1 := by
  change (completionWreathToRationalSeries u c (completionMap f r)).right = 1
  rw [(completionWreathToRationalSeries_observe u c _ (by omega : 0 < n + 2)
    (completionProjection_map_of_projection_eq f h)).1]
  change Multiplicative.ofAdd (((f A.first).right.toAdd : ℚ) * u) = 1
  rw [A.firstLamp]
  simp

/-- The first series agrees in low degree with evaluation of the Laurent truncation. -/
theorem surfaceSeriesMap_coeff_of_approximation {f : G →* IntegralWreath} {x y : G}
    {n : ℕ} (A : SurfaceApproximation f x y n) {r : Completion G} (u c : ℚ)
    (h : completionProjection G (n + 2) r =
      completionProjection G (n + 2) (completionUnit G A.first)) {k : ℕ} (hk : k < n + 2) :
    PowerSeries.coeff k (surfaceSeriesMap f u c r).left.toAdd =
      PowerSeries.coeff k (PowerSeries.C c * rationalLampEvaluation u A.truncation) := by
  have hz := coeff_rationalLampEvaluation_eq_zero_of_mem u A.lampError hk
  rw [map_sub, map_sub, sub_eq_zero] at hz
  change PowerSeries.coeff k (completionWreathToRationalSeries u c (completionMap f r)).left.toAdd = _
  rw [(completionWreathToRationalSeries_observe u c _ (by omega : 0 < n + 2)
    (completionProjection_map_of_projection_eq f h)).2 k hk]
  change PowerSeries.coeff k (PowerSeries.C c *
    rationalLampEvaluation u (lampLaurent (f A.first).left.toAdd)) = _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hz]

/-- Equal rational series imply equality of every prescribed even coefficient. The exponential
parameter and the lamp scaling must be nonzero. -/
theorem surface_coefficients_eq_of_same_series {f : G →* IntegralWreath} {x y : G}
    {A B : (n : ℕ) → SurfaceApproximation f x y n} {a b : ℕ → ℤ}
    (hA : ∀ n, SurfaceApproximation.Advance (A n) (a (n + 2)) (A (n + 1)))
    (hB : ∀ n, SurfaceApproximation.Advance (B n) (b (n + 2)) (B (n + 1)))
    (hzero : (A 0).truncation = (B 0).truncation) {r s : Completion G}
    (hr : ∀ n, completionProjection G (n + 2) r =
      completionProjection G (n + 2) (completionUnit G (A n).first))
    (hs : ∀ n, completionProjection G (n + 2) s =
      completionProjection G (n + 2) (completionUnit G (B n).first))
    {u c : ℚ} (hu : u ≠ 0) (hc : c ≠ 0)
    (heq : (surfaceSeriesMap f u c r).left.toAdd = (surfaceSeriesMap f u c s).left.toAdd) :
    ∀ n, Even (n + 2) → a (n + 2) = b (n + 2) := by
  have hcompare (n k : ℕ) (hk : k < n + 2) :
      PowerSeries.coeff k (PowerSeries.C c * rationalLampEvaluation u (A n).truncation) =
        PowerSeries.coeff k (PowerSeries.C c * rationalLampEvaluation u (B n).truncation) :=
    (surfaceSeriesMap_coeff_of_approximation (A n) u c (hr n) hk).symm.trans
      ((congrArg (PowerSeries.coeff k) heq).trans
        (surfaceSeriesMap_coeff_of_approximation (B n) u c (hs n) hk))
  have hnext (n : ℕ) (hprev : (A n).truncation = (B n).truncation) :
      (A (n + 1)).truncation = (B (n + 1)).truncation ∧
        (Even (n + 2) → a (n + 2) = b (n + 2)) := by
    obtain ⟨a', ha', ha_even⟩ := (hA n).coefficient
    obtain ⟨b', hb', hb_even⟩ := (hB n).coefficient
    have h := hcompare (n + 1) (n + 2) (by omega)
    simp only [ha', hb', hprev, map_add, mul_add, PowerSeries.coeff_C_mul,
      coeff_rationalLampEvaluation_leading] at h
    have hcast : (a' : ℚ) = (b' : ℚ) :=
      mul_left_cancel₀ (pow_ne_zero _ hu) (mul_left_cancel₀ hc (add_left_cancel h))
    have hab : a' = b' := by exact_mod_cast hcast
    exact ⟨by rw [ha', hb', hprev, hab],
      fun hEven => (ha_even hEven).symm.trans (hab.trans (hb_even hEven))⟩
  have htrunc (n : ℕ) : (A n).truncation = (B n).truncation := by
    induction n with
    | zero => exact hzero
    | succ n ih => exact (hnext n ih).1
  intro n hEven
  exact (hnext n (htrunc n)).2 hEven

end
end HZFormalization
