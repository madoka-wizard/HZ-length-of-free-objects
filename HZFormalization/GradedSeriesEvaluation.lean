import HZFormalization.GradedProductExponential
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Formal power series in a degree-raising operator -/

namespace HZFormalization.GradedExponential

open scoped BigOperators

noncomputable section

section Nilpotent

variable {A : Type*} [Ring A] [Algebra ℚ A]

private theorem aeval_trunc_coe_eq (x : A) {n : ℕ} (hx : x ^ n = 0) (p : Polynomial ℚ) :
    Polynomial.aeval x (PowerSeries.trunc n (p : PowerSeries ℚ)) = Polynomial.aeval x p := by
  rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range,
    Polynomial.aeval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right n _))]
  simp only [Polynomial.coeff_coe, Algebra.smul_def]
  apply Finset.sum_subset (Finset.range_mono (le_max_left n _))
  intro i _ hi
  have hn : n ≤ i := Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h)
  simp [pow_eq_zero_of_le hn hx]

/-- A series acts at a nilpotent element by its finite truncation. -/
private def nilpotentSeriesEvaluation (x : A) (n : ℕ) (hx : x ^ (n + 1) = 0) :
    PowerSeries ℚ →+* A where
  toFun p := Polynomial.aeval x (PowerSeries.trunc (n + 1) p)
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by rw [PowerSeries.trunc_one, map_one]
  map_add' p q := by rw [map_add, map_add]
  map_mul' p q := by
    rw [← map_mul]
    have h := aeval_trunc_coe_eq x hx (PowerSeries.trunc (n + 1) p * PowerSeries.trunc (n + 1) q)
    rw [Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc] at h
    exact h

end Nilpotent

variable (M : ℕ → Type*) [∀ n, AddCommGroup (M n)] [∀ n, Module ℚ (M n)]

/-- Evaluate a rational formal series at an operator, coordinate by coordinate. -/
def series (T : Module.End ℚ (∀ n, M n)) (F : PowerSeries ℚ) : Module.End ℚ (∀ n, M n) :=
  LinearMap.pi fun n => ∑ k ∈ Finset.range (n + 1),
    PowerSeries.coeff k F • (LinearMap.proj n).comp (T ^ k)

theorem series_apply (T : Module.End ℚ (∀ n, M n)) (F : PowerSeries ℚ) (x : ∀ n, M n) (n : ℕ) :
    series M T F x n = ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F • ((T ^ k) x) n := by
  simp only [series, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

private def truncatedOperator (T : Module.End ℚ (∀ n, M n)) (hT : Raises M T) (n : ℕ) :
    Module.End ℚ ((∀ n, M n) ⧸ filtration M (n + 1)) :=
  (filtration M (n + 1)).mapQ (filtration M (n + 1)) T
    (fun _ hx => filtration_antitone M (Nat.le_succ _) (hT hx))

private theorem truncatedOperator_pow_mkQ (T : Module.End ℚ (∀ n, M n)) (hT : Raises M T)
    (n k : ℕ) (x : ∀ n, M n) :
    (truncatedOperator M T hT n ^ k) ((filtration M (n + 1)).mkQ x) =
      (filtration M (n + 1)).mkQ ((T ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', Module.End.mul_apply, ih]
    rfl

private theorem truncatedOperator_nilpotent (T : Module.End ℚ (∀ n, M n)) (hT : Raises M T) (n : ℕ) :
    truncatedOperator M T hT n ^ (n + 1) = 0 := by
  apply (filtration M (n + 1)).quot_hom_ext
  intro x
  rw [show Submodule.Quotient.mk x = (filtration M (n + 1)).mkQ x from rfl,
    truncatedOperator_pow_mkQ, LinearMap.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero (p := filtration M (n + 1))).mpr
    (pow_mem_filtration_self M hT x (n + 1))

private theorem series_mkQ (T : Module.End ℚ (∀ n, M n)) (hT : Raises M T)
    (n : ℕ) (F : PowerSeries ℚ) (x : ∀ n, M n) :
    (filtration M (n + 1)).mkQ (series M T F x) =
      (nilpotentSeriesEvaluation (truncatedOperator M T hT n) n
        (truncatedOperator_nilpotent M T hT n) F) ((filtration M (n + 1)).mkQ x) := by
  let f (k : ℕ) : ∀ n, M n := PowerSeries.coeff k F • (T ^ k) x
  let s := ∑ k ∈ Finset.range (n + 1), f k
  have hs (i : ℕ) (hi : i < n + 1) : series M T F x i = s i := by
    rw [series_apply]
    change (∑ k ∈ Finset.range (i + 1), f k i) = s i
    rw [show s i = ∑ k ∈ Finset.range (n + 1), f k i from Finset.sum_apply i _ _]
    apply Finset.sum_subset (Finset.range_mono hi)
    intro k _ hk
    have hik : i < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    change PowerSeries.coeff k F • ((T ^ k) x) i = 0
    rw [pow_mem_filtration_self M hT x k i hik, smul_zero]
  have hq : (filtration M (n + 1)).mkQ (series M T F x) = (filtration M (n + 1)).mkQ s :=
    (Submodule.Quotient.eq _).mpr (fun i hi => by rw [Pi.sub_apply, hs i hi, sub_self])
  rw [hq]
  change (filtration M (n + 1)).mkQ s =
    (Polynomial.aeval (truncatedOperator M T hT n) (PowerSeries.trunc (n + 1) F))
      ((filtration M (n + 1)).mkQ x)
  rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [s, f, map_sum, map_smul, LinearMap.sum_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply, truncatedOperator_pow_mkQ]

private theorem eq_of_positive_truncations {x y : ∀ n, M n}
    (h : ∀ n, (filtration M (n + 1)).mkQ x = (filtration M (n + 1)).mkQ y) : x = y := by
  funext n
  exact sub_eq_zero.mp ((Submodule.Quotient.eq _).mp (h n) n (Nat.lt_succ_self n))

/-- Rational formal series act on the graded product through every degree-raising operator. -/
def seriesEvaluation (T : Module.End ℚ (∀ n, M n)) (hT : Raises M T) :
    PowerSeries ℚ →+* Module.End ℚ (∀ n, M n) where
  toFun := series M T
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply eq_of_positive_truncations M
    intro n
    rw [series_mkQ M T hT, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  map_one' := by
    apply LinearMap.ext
    intro x
    apply eq_of_positive_truncations M
    intro n
    rw [series_mkQ M T hT, map_one]
    rfl
  map_add' F G := by
    apply LinearMap.ext
    intro x
    apply eq_of_positive_truncations M
    intro n
    rw [series_mkQ M T hT, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      series_mkQ M T hT, series_mkQ M T hT]
  map_mul' F G := by
    apply LinearMap.ext
    intro x
    apply eq_of_positive_truncations M
    intro n
    rw [series_mkQ M T hT, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      series_mkQ M T hT, series_mkQ M T hT]

/-- The corresponding module structure over rational formal series. -/
@[implicit_reducible]
def seriesModule (T : Module.End ℚ (∀ n, M n)) (hT : Raises M T) :
    Module (PowerSeries ℚ) (∀ n, M n) :=
  Module.compHom _ (seriesEvaluation M T hT)

end
end HZFormalization.GradedExponential
