import HZFormalization.SurfaceComparison
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # The affine exponential action used in the insertion comparison -/

namespace HZFormalization

noncomputable section

/-- The exponential difference divided by the power-series variable. -/
def exponentialDifferenceQuotient (u : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (PowerSeries.rescale u (PowerSeries.exp ℚ) - 1)

theorem exponentialDifference_eq_X_mul (u : ℚ) :
    PowerSeries.rescale u (PowerSeries.exp ℚ) - 1 = PowerSeries.X * exponentialDifferenceQuotient u := by
  have hz : PowerSeries.constantCoeff (PowerSeries.rescale u (PowerSeries.exp ℚ) - 1) = 0 := by
    rw [← rationalLampEvaluation_augmentGenerator, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    apply coeff_rationalLampEvaluation_eq_zero_of_mem u (n := 1)
    · rw [pow_one, wreathAugmentationIdeal]
      exact Ideal.subset_span (by simp)
    · omega
  have h := PowerSeries.eq_X_mul_shift_add_const (PowerSeries.rescale u (PowerSeries.exp ℚ) - 1)
  rw [hz, map_zero, add_zero] at h
  exact h

@[simp] theorem exponentialDifferenceQuotient_constantCoeff (u : ℚ) :
    PowerSeries.constantCoeff (exponentialDifferenceQuotient u) = u := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, exponentialDifferenceQuotient, PowerSeries.coeff_mk]
  simp [PowerSeries.coeff_rescale]

private theorem exponentialDifferenceQuotient_one_isUnit : IsUnit (exponentialDifferenceQuotient 1) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private def exponentialDifferenceUnit : (PowerSeries ℚ)ˣ := exponentialDifferenceQuotient_one_isUnit.unit

private theorem exponentialDifferenceUnit_val :
    (exponentialDifferenceUnit : PowerSeries ℚ) = exponentialDifferenceQuotient 1 :=
  exponentialDifferenceQuotient_one_isUnit.unit_spec

/-- The formal series quotient of the exponential difference at `u` by the one at `1`. -/
def exponentialAffineCoeff (u : ℚ) : PowerSeries ℚ :=
  (↑exponentialDifferenceUnit⁻¹ : PowerSeries ℚ) * exponentialDifferenceQuotient u

theorem exponentialAffineCoeff_mul (u : ℚ) :
    (PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) - 1) * exponentialAffineCoeff u =
      PowerSeries.rescale u (PowerSeries.exp ℚ) - 1 := by
  rw [exponentialAffineCoeff, exponentialDifference_eq_X_mul 1,
    exponentialDifference_eq_X_mul u, ← exponentialDifferenceUnit_val]
  simp [mul_assoc, ← mul_assoc (exponentialDifferenceUnit : PowerSeries ℚ)]

private theorem exponentialDifference_one_ne_zero :
    PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) - 1 ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  simp at hc

@[simp] theorem exponentialAffineCoeff_zero : exponentialAffineCoeff 0 = 0 := by
  apply mul_left_cancel₀ exponentialDifference_one_ne_zero
  rw [exponentialAffineCoeff_mul, mul_zero]
  simp

@[simp] theorem exponentialAffineCoeff_one : exponentialAffineCoeff 1 = 1 := by
  apply mul_left_cancel₀ exponentialDifference_one_ne_zero
  rw [exponentialAffineCoeff_mul, mul_one]

/-- The coefficient in the affine action satisfies the cocycle identity. -/
theorem exponentialAffineCoeff_add (u v : ℚ) : exponentialAffineCoeff (u + v) =
    exponentialAffineCoeff u + PowerSeries.rescale u (PowerSeries.exp ℚ) * exponentialAffineCoeff v := by
  apply mul_left_cancel₀ exponentialDifference_one_ne_zero
  rw [exponentialAffineCoeff_mul, mul_add, exponentialAffineCoeff_mul,
    mul_left_comm (PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) - 1), exponentialAffineCoeff_mul,
    ← PowerSeries.exp_mul_exp_eq_exp_add]
  ring

variable (M : Type) [AddCommGroup M] [Module (PowerSeries ℚ) M]

/-- Formal units act on the additive group of a formal-series module. -/
def seriesUnitModuleAction : (PowerSeries ℚ)ˣ →* MulAut (Multiplicative M) where
  toFun u :=
    { toFun := fun m => Multiplicative.ofAdd ((u : PowerSeries ℚ) • m.toAdd)
      invFun := fun m => Multiplicative.ofAdd ((↑u⁻¹ : PowerSeries ℚ) • m.toAdd)
      left_inv := by intro m; simp [← mul_smul]
      right_inv := by intro m; simp [← mul_smul]
      map_mul' := by
        intro m n
        change Multiplicative.ofAdd ((u : PowerSeries ℚ) • (m.toAdd + n.toAdd)) =
          Multiplicative.ofAdd ((u : PowerSeries ℚ) • m.toAdd + (u : PowerSeries ℚ) • n.toAdd)
        rw [smul_add] }
  map_one' := by
    apply MulEquiv.ext
    intro m
    change Multiplicative.ofAdd ((1 : PowerSeries ℚ) • m.toAdd) = m
    simp
  map_mul' u v := by
    apply MulEquiv.ext
    intro m
    change Multiplicative.ofAdd ((↑(u * v) : PowerSeries ℚ) • m.toAdd) =
      Multiplicative.ofAdd ((u : PowerSeries ℚ) • ((v : PowerSeries ℚ) • m.toAdd))
    rw [Units.val_mul, mul_smul]

/-- Exponential action on a module over rational formal power series. -/
def rationalExponentialModuleAction : Multiplicative ℚ →* MulAut (Multiplicative M) :=
  (seriesUnitModuleAction M).comp rationalExpUnits

abbrev RationalSeriesModuleGroup :=
  Multiplicative M ⋊[rationalExponentialModuleAction M] Multiplicative ℚ

variable {M}

/-- The affine comparison map of Lemma 6.22, for any realized action of rational formal series
on the insertion module. -/
def rationalSeriesAffineMap (m n : M) : RationalSeriesGroup →* RationalSeriesModuleGroup M where
  toFun g := ⟨Multiplicative.ofAdd (g.left.toAdd • m + exponentialAffineCoeff g.right.toAdd • n), g.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd ((0 : PowerSeries ℚ) • m + exponentialAffineCoeff 0 • n) = 1
      simp
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change (g.left.toAdd + PowerSeries.rescale g.right.toAdd (PowerSeries.exp ℚ) * h.left.toAdd) • m +
          exponentialAffineCoeff (g.right.toAdd + h.right.toAdd) • n =
        (g.left.toAdd • m + exponentialAffineCoeff g.right.toAdd • n) +
          PowerSeries.rescale g.right.toAdd (PowerSeries.exp ℚ) •
            (h.left.toAdd • m + exponentialAffineCoeff h.right.toAdd • n)
      simp only [exponentialAffineCoeff_add, add_smul, mul_smul, smul_add]
      abel
    · rfl

@[simp] theorem rationalSeriesAffineMap_lamp (m n : M) (P : PowerSeries ℚ) :
    rationalSeriesAffineMap m n ⟨Multiplicative.ofAdd P, 1⟩ = ⟨Multiplicative.ofAdd (P • m), 1⟩ := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (P • m + exponentialAffineCoeff 0 • n) = _
    simp
  · rfl

@[simp] theorem rationalSeriesAffineMap_shift (m n : M) :
    rationalSeriesAffineMap m n ⟨1, Multiplicative.ofAdd (1 : ℚ)⟩ =
      ⟨Multiplicative.ofAdd n, Multiplicative.ofAdd (1 : ℚ)⟩ := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd ((0 : PowerSeries ℚ) • m + exponentialAffineCoeff 1 • n) = _
    simp
  · rfl

/-- The transported surface family in equation (6.16). The insertion module's action by
formal series and its lowering filtration are the remaining insertion-specific inputs. -/
theorem exists_surface_family_in_affine_module (m n : M)
    (N : ℕ → Subgroup (Multiplicative M)) (hzero : N 0 = ⊤)
    (hstep : ∀ i (a : Multiplicative ℚ) (v : Multiplicative M), v ∈ N i →
      rationalExponentialModuleAction M a v * v⁻¹ ∈ N (i + 1))
    (hsep : ∀ v : Multiplicative M, (∀ i, v ∈ N i) → v = 1)
    (hab : Function.Surjective (Abelianization.map (completionUnit SurfaceFreeGroup)))
    (ν : Completion SurfaceFreeGroup →* RationalSeriesModuleGroup M)
    (hx : ν (completionUnit SurfaceFreeGroup surfaceFreeX) = ⟨Multiplicative.ofAdd m, 1⟩)
    (hy : ν (completionUnit SurfaceFreeGroup surfaceFreeY) =
      ⟨Multiplicative.ofAdd n, Multiplicative.ofAdd (1 : ℚ)⟩) :
    ∃ S : Set (PowerSeries ℚ), ¬ S.Countable ∧ ∀ P ∈ S, ∃ r s : Completion SurfaceFreeGroup,
      inverseFirstCommutator r (completionUnit SurfaceFreeGroup surfaceFreeX) *
        inverseFirstCommutator s (completionUnit SurfaceFreeGroup surfaceFreeY) = 1 ∧
      ν r = ⟨Multiplicative.ofAdd (P • m), 1⟩ ∧ ν s = 1 := by
  obtain ⟨S, hS, hw⟩ := exists_surface_family_in_filtered_semidirect (rationalExponentialModuleAction M)
    N hzero hstep hsep hab ν (rationalSeriesAffineMap m n)
    (by simpa only [rationalSeriesAffineMap_lamp, one_smul] using hx)
    (by simpa only [rationalSeriesAffineMap_shift] using hy)
  exact ⟨S, hS, fun P hP => by simpa only [rationalSeriesAffineMap_lamp] using hw P hP⟩

end
end HZFormalization
