import HZFormalization.RationalExponentialField
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Rational functions as fractions of Laurent polynomials -/

namespace HZFormalization

noncomputable section

/-- Evaluate the rational Laurent polynomial variable at the rational function variable. -/
def rationalLaurentEvaluation : LaurentPolynomial ℚ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ RatFunc.C rationalFunctionVariable

@[simp] theorem rationalLaurentEvaluation_toLaurent (p : Polynomial ℚ) :
    rationalLaurentEvaluation (Polynomial.toLaurent p) = algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
  rw [rationalLaurentEvaluation, LaurentPolynomial.eval₂_toLaurent]
  simpa only [Polynomial.aeval_def, RatFunc.algebraMap_eq_C, rationalFunctionVariable, Units.val_mk0] using
    RatFunc.aeval_X_left_eq_algebraMap p

/-- The rational function field as an algebra over rational Laurent polynomials. -/
abbrev rationalLaurentAlgebra : Algebra (LaurentPolynomial ℚ) (RatFunc ℚ) :=
  rationalLaurentEvaluation.toAlgebra

local instance : Algebra (LaurentPolynomial ℚ) (RatFunc ℚ) := rationalLaurentAlgebra

local instance : IsScalarTower (Polynomial ℚ) (LaurentPolynomial ℚ) (RatFunc ℚ) :=
  IsScalarTower.of_algebraMap_eq fun p => (rationalLaurentEvaluation_toLaurent p).symm

/-- The fraction field of the base Laurent ring in Section 6.9. -/
theorem rationalFunction_isFractionRing_laurentPolynomial :
    IsFractionRing (LaurentPolynomial ℚ) (RatFunc ℚ) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (Polynomial.X : Polynomial ℚ)) _ _

theorem rationalLaurentEvaluation_injective : Function.Injective rationalLaurentEvaluation := by
  letI := rationalFunction_isFractionRing_laurentPolynomial
  exact IsFractionRing.injective (LaurentPolynomial ℚ) (RatFunc ℚ)

@[simp] theorem rationalLaurentEvaluation_T (n : ℤ) :
    rationalLaurentEvaluation (LaurentPolynomial.T n) =
      (rationalFunctionVariable ^ n : (RatFunc ℚ)ˣ).val :=
  LaurentPolynomial.eval₂_T _ _ _

end
end HZFormalization
