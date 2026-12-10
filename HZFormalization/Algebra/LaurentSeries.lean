import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Laurent polynomials evaluated at the formal unit `1 + X`

The evaluation is injective by translation of polynomials and clearing negative powers. In
particular, the differences of opposite nonzero powers form a linearly independent family.
-/

namespace HZFormalization.LaurentSeries

variable {K : Type*} [CommRing K]

/-- Laurent evaluation at a unit of the formal power series ring. -/
noncomputable def eval (q : (PowerSeries K)ˣ) : LaurentPolynomial K →ₐ[K] PowerSeries K where
  __ := LaurentPolynomial.eval₂ (algebraMap K (PowerSeries K)) q
  commutes' k := LaurentPolynomial.eval₂_C _ _ k

@[simp] theorem eval_T (q : (PowerSeries K)ˣ) (n : ℤ) :
    eval q (LaurentPolynomial.T n) = ↑(q ^ n) := LaurentPolynomial.eval₂_T _ _ _

private theorem polynomialEvaluation_eq (q : (PowerSeries K)ˣ)
    (hq : (q : PowerSeries K) = 1 + PowerSeries.X) :
    (eval q).comp Polynomial.toLaurentAlg =
      (Polynomial.coeToPowerSeries.algHom K).comp (Polynomial.taylorAlgHom 1) := by
  apply Polynomial.algHom_ext
  simp [hq, add_comm]

/-- Evaluation at `1 + X` embeds the Laurent polynomial ring into formal series. -/
theorem eval_injective (q : (PowerSeries K)ˣ) (hq : (q : PowerSeries K) = 1 + PowerSeries.X) :
    Function.Injective (eval q) := by
  have hpoly : Function.Injective ((eval q).comp Polynomial.toLaurentAlg) := by
    rw [polynomialEvaluation_eq q hq]
    have hcoe : Function.Injective (Polynomial.coeToPowerSeries.algHom (R := K) K) := by
      intro f g h
      exact Polynomial.coe_injective K (by simpa using h)
    exact hcoe.comp (Polynomial.taylor_injective 1)
  change Function.Injective (eval q).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.2
  intro f hf
  change eval q f = 0 at hf
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have hvanish : eval q p.toLaurent = 0 := by rw [hp, map_mul, hf, zero_mul]
  have hp0 : p = 0 := hpoly (by simp [hvanish])
  rw [hp0, map_zero] at hp
  have hcancel := congrArg (fun a : LaurentPolynomial K => a * LaurentPolynomial.T (-(n : ℤ))) hp
  simpa using hcancel.symm

/-- The difference between the negative and positive powers with exponent magnitude `n + 1`. -/
noncomputable def signedMonomial (K : Type*) [CommRing K] (n : ℕ) : LaurentPolynomial K :=
  LaurentPolynomial.T (-(n + 1 : ℤ)) - LaurentPolynomial.T (n + 1 : ℤ)

private theorem signedMonomial_coeff (n i : ℕ) :
    signedMonomial K n (-(i + 1 : ℤ)) = if n = i then 1 else 0 := by
  change (LaurentPolynomial.T (-(n + 1 : ℤ)) : LaurentPolynomial K) (-(i + 1 : ℤ)) -
    (LaurentPolynomial.T (n + 1 : ℤ) : LaurentPolynomial K) (-(i + 1 : ℤ)) = _
  rw [LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
    if_neg (by omega : (n + 1 : ℤ) ≠ -(i + 1 : ℤ)), sub_zero]
  by_cases h : n = i
  · subst i
    simp
  · rw [if_neg (by omega : -(n + 1 : ℤ) ≠ -(i + 1 : ℤ)), if_neg h]

theorem signedMonomial_independent (K : Type*) [CommRing K] :
    LinearIndependent K (signedMonomial K) := by
  classical
  apply linearIndependent_iff'.2
  intro s c hsum i hi
  let coeff : LaurentPolynomial K →ₗ[K] K := Finsupp.lapply (-(i + 1 : ℤ))
  have h := congrArg coeff hsum
  simp only [map_sum, map_smul, map_zero] at h
  change (∑ j ∈ s, c j • signedMonomial K j (-(i + 1 : ℤ))) = 0 at h
  rw [Finset.sum_eq_single_of_mem i hi (by
    intro j _ hji
    rw [signedMonomial_coeff, if_neg hji, smul_zero])] at h
  rw [signedMonomial_coeff, if_pos (rfl : i = i), smul_eq_mul, mul_one] at h
  exact h

theorem signedPower_independent (q : (PowerSeries K)ˣ) (hq : (q : PowerSeries K) = 1 + PowerSeries.X) :
    LinearIndependent K (fun n : ℕ => eval q (signedMonomial K n)) :=
  (signedMonomial_independent K).map' (eval q).toLinearMap
    (LinearMap.ker_eq_bot.mpr (eval_injective q hq))

/-- All integral Laurent powers are independent over the coefficient ring. -/
theorem powers_independent (q : (PowerSeries K)ˣ) (hq : (q : PowerSeries K) = 1 + PowerSeries.X) :
    LinearIndependent K (fun n : ℤ => (↑(q ^ n) : PowerSeries K)) := by
  have h : LinearIndependent K (LaurentPolynomial.T (R := K)) := Finsupp.linearIndependent_single_one K ℤ
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, eval_T] using
    h.map' (eval q).toLinearMap (LinearMap.ker_eq_bot.mpr (eval_injective q hq))

end HZFormalization.LaurentSeries
