import HZFormalization.SurfaceExponential
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # Rational functions in the exponential coordinate -/

namespace HZFormalization

noncomputable section

/-- The formal Laurent field, represented as the fraction field of the formal power series. -/
abbrev RationalLaurentField := FractionRing (PowerSeries ℚ)

/-- The embedding of the lamp power series in the Laurent field. -/
def rationalSeriesIntoLaurent : PowerSeries ℚ →+* RationalLaurentField := algebraMap _ _

theorem rationalSeriesIntoLaurent_injective : Function.Injective rationalSeriesIntoLaurent :=
  IsFractionRing.injective _ _

/-- Polynomial evaluation in the formal exponential. -/
def rationalExponentialPolynomial : Polynomial ℚ →+* PowerSeries ℚ :=
  (Polynomial.aeval (PowerSeries.exp ℚ)).toRingHom

private theorem constantCoeff_rationalExponentialPolynomial (p : Polynomial ℚ) :
    PowerSeries.constantCoeff (rationalExponentialPolynomial p) = p.eval 1 := by
  have h : PowerSeries.constantCoeff.comp rationalExponentialPolynomial = Polynomial.evalRingHom 1 := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [rationalExponentialPolynomial, PowerSeries.algebraMap_eq]
    · simp [rationalExponentialPolynomial]
  exact DFunLike.congr_fun h p

/-- The exponential is transcendental over the rationals. Factor a nonzero polynomial
at the scalar (1) and evaluate the residual factor on the constant coefficient. -/
theorem rationalExponentialPolynomial_injective : Function.Injective rationalExponentialPolynomial := by
  intro p q hpq
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨r, hr, hr₀⟩ := (p - q).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 1
  have hmap : rationalExponentialPolynomial (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have hexp : (PowerSeries.exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.coeff 1) h
    simp at hc
  have hres : rationalExponentialPolynomial r ≠ 0 := by
    intro h
    apply hr₀
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← constantCoeff_rationalExponentialPolynomial, h, map_zero]
  have hv : rationalExponentialPolynomial (Polynomial.X - Polynomial.C 1) = PowerSeries.exp ℚ - 1 := by
    simp [rationalExponentialPolynomial]
  rw [hr, map_mul, map_pow, hv] at hmap
  exact (mul_ne_zero (pow_ne_zero _ hexp) hres) hmap

/-- Embed the rational function field with its variable sent to the formal exponential. -/
def rationalExponentialField : RatFunc ℚ →+* RationalLaurentField :=
  IsFractionRing.lift (K := RatFunc ℚ)
    (g := rationalSeriesIntoLaurent.comp rationalExponentialPolynomial)
    (rationalSeriesIntoLaurent_injective.comp rationalExponentialPolynomial_injective)

/-- Scalar multiplication through the exponential embedding of rational functions. -/
abbrev rationalExponentialAlgebra : Algebra (RatFunc ℚ) RationalLaurentField :=
  rationalExponentialField.toAlgebra

theorem rationalExponentialField_X :
    rationalExponentialField RatFunc.X = rationalSeriesIntoLaurent (PowerSeries.exp ℚ) := by
  rw [← RatFunc.algebraMap_X, rationalExponentialField, IsFractionRing.lift_algebraMap]
  simp [rationalExponentialPolynomial]

/-- Countability of the coefficient field, by representing elements with two polynomials. -/
theorem countable_rational_functions : Countable (RatFunc ℚ) := by
  letI : Countable (Polynomial ℚ) :=
    (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
  let value (pq : Polynomial ℚ × Polynomial ℚ) : RatFunc ℚ :=
    algebraMap _ _ pq.1 / algebraMap _ _ pq.2
  have hs : Function.Surjective value := fun r => ⟨⟨r.num, r.denom⟩, r.num_div_denom⟩
  exact hs.countable

/-- The Laurent variable as a unit in the rational function field. -/
def rationalFunctionVariable : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

theorem rationalExponentialField_variable :
    Units.map rationalExponentialField.toMonoidHom rationalFunctionVariable =
      Units.map rationalSeriesIntoLaurent.toMonoidHom (rationalExpUnit 1) := by
  apply Units.ext
  simpa [rationalFunctionVariable, rationalExpUnit, PowerSeries.rescale_one] using rationalExponentialField_X

/-- Integral Laurent polynomials evaluated at the rational function variable. -/
def rationalFunctionLampEvaluation : LaurentPolynomial ℤ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) rationalFunctionVariable

/-- Integral Laurent lamps have the same images through either coordinate realization. -/
theorem rationalExponentialField_lamp (p : LaurentPolynomial ℤ) :
    rationalExponentialField (rationalFunctionLampEvaluation p) =
      rationalSeriesIntoLaurent (rationalLampEvaluation 1 p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    simp only [rationalFunctionLampEvaluation, rationalLampEvaluation, map_mul, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, Int.coe_castRingHom, map_intCast]
    have h := congrArg Units.val (congrArg (fun v : (RationalLaurentField)ˣ => v ^ n) rationalExponentialField_variable)
    simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] using congrArg
      (fun x : RationalLaurentField => (a : RationalLaurentField) * x) h

end
end HZFormalization
