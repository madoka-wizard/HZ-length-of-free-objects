import HZFormalization.GroupAlgebraOreInversion
import HZFormalization.GroupAlgebraSmallProducts
import HZFormalization.RationalLaurentFraction
import Mathlib.Algebra.Algebra.Rat

/-! # The cyclic base of the rational Ore fraction tower -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

/-- The rational group algebra of the infinite cyclic group. -/
abbrev CyclicRationalGroupRing := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The basis element indexed by an integer is the corresponding Laurent monomial. -/
def cyclicGroupRingToLaurent : CyclicRationalGroupRing ≃+* LaurentPolynomial ℚ :=
  (AddMonoidAlgebra.toMultiplicative ℚ ℤ).symm

@[simp] theorem cyclicGroupRingToLaurent_of (n : Multiplicative ℤ) :
    cyclicGroupRingToLaurent (MonoidAlgebra.of ℚ (Multiplicative ℤ) n) = LaurentPolynomial.T n.toAdd := by
  change (AddMonoidAlgebra.toMultiplicative ℚ ℤ).symm (MonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single n.toAdd 1
  simp [AddMonoidAlgebra.toMultiplicative]

/-- The embedding of the cyclic group algebra in the rational function field. -/
def cyclicGroupRingToRatFunc : CyclicRationalGroupRing →+* RatFunc ℚ :=
  rationalLaurentEvaluation.comp cyclicGroupRingToLaurent.toRingHom

theorem cyclicGroupRingToRatFunc_injective : Function.Injective cyclicGroupRingToRatFunc :=
  rationalLaurentEvaluation_injective.comp cyclicGroupRingToLaurent.injective

section Ore

variable [OreLocalization.OreSet CyclicRationalGroupRing⁰]

/-- The cyclic base field using the Ore construction. -/
abbrev CyclicOreField := GroupAlgebraOreDivisionRing (Multiplicative ℤ)

/-- The rational function embedding extends to the cyclic Ore fractions. -/
def cyclicOreToRatFunc : CyclicOreField →+* RatFunc ℚ :=
  oreFractionLift cyclicGroupRingToRatFunc cyclicGroupRingToRatFunc_injective

@[simp] theorem cyclicOreToRatFunc_numerator (r : CyclicRationalGroupRing) :
    cyclicOreToRatFunc (oreFractionNumerator CyclicRationalGroupRing r) = cyclicGroupRingToRatFunc r :=
  oreFractionLift_numerator _ _ _

theorem cyclicOreToRatFunc_surjective : Function.Surjective cyclicOreToRatFunc := by
  intro f
  letI : Algebra (LaurentPolynomial ℚ) (RatFunc ℚ) := rationalLaurentAlgebra
  letI : IsFractionRing (LaurentPolynomial ℚ) (RatFunc ℚ) := rationalFunction_isFractionRing_laurentPolynomial
  obtain ⟨p, q, _, h⟩ := IsFractionRing.div_surjective (LaurentPolynomial ℚ) f
  refine ⟨oreFractionNumerator CyclicRationalGroupRing (cyclicGroupRingToLaurent.symm p) /
    oreFractionNumerator CyclicRationalGroupRing (cyclicGroupRingToLaurent.symm q), ?_⟩
  rw [map_div₀, cyclicOreToRatFunc_numerator, cyclicOreToRatFunc_numerator]
  change rationalLaurentEvaluation (cyclicGroupRingToLaurent (cyclicGroupRingToLaurent.symm p)) /
    rationalLaurentEvaluation (cyclicGroupRingToLaurent (cyclicGroupRingToLaurent.symm q)) = f
  rw [cyclicGroupRingToLaurent.apply_symm_apply, cyclicGroupRingToLaurent.apply_symm_apply]
  exact h

/-- The cyclic Ore field is the rational function field over the rationals. -/
def cyclicOreEquivRatFunc : CyclicOreField ≃ₐ[ℚ] RatFunc ℚ :=
  AlgEquiv.ofBijective { cyclicOreToRatFunc with commutes' := cyclicOreToRatFunc.map_rat_algebraMap }
    ⟨cyclicOreToRatFunc.injective, cyclicOreToRatFunc_surjective⟩

/-- The Ore field at the cyclic base is countable, as required in Lemma 6.6. -/
theorem countable_cyclicOreField : Countable CyclicOreField := by
  letI : Countable (RatFunc ℚ) := countable_rational_functions
  exact cyclicOreEquivRatFunc.injective.countable

/-- The canonical group map sends the integer exponent to the same power of the
rational function variable. -/
theorem cyclicOreEquivRatFunc_unit (n : Multiplicative ℤ) :
    Units.map cyclicOreEquivRatFunc.toRingEquiv.toMonoidHom
      (groupAlgebraOreUnit (Multiplicative ℤ) n) = rationalFunctionVariable ^ n.toAdd := by
  apply Units.ext
  change cyclicOreToRatFunc
      (oreFractionNumerator CyclicRationalGroupRing (MonoidAlgebra.of ℚ (Multiplicative ℤ) n)) = _
  rw [cyclicOreToRatFunc_numerator]
  change rationalLaurentEvaluation (cyclicGroupRingToLaurent (MonoidAlgebra.of ℚ (Multiplicative ℤ) n)) = _
  rw [cyclicGroupRingToLaurent_of, rationalLaurentEvaluation_T]

end Ore
end
end HZFormalization
