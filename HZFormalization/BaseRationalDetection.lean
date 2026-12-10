import HZFormalization.BaseLampFamily
import HZFormalization.FinitelyGeneratedCompletion
import HZFormalization.RationalExponentialField

/-! # The base detection homomorphism -/

namespace HZFormalization

noncomputable section

/-- Integer shifts in the rational exponential model. -/
def integerToRationalShift : Multiplicative ℤ →* Multiplicative ℚ :=
  (Int.castAddHom ℚ).toMultiplicative

theorem integerToRationalShift_injective : Function.Injective integerToRationalShift :=
  fun _ _ h => Multiplicative.toAdd.injective (Int.cast_injective (congrArg Multiplicative.toAdd h))

/-- Integer shifts act on the rational function field by powers of its variable. -/
def rationalFunctionShiftUnits : Multiplicative ℤ →* (RatFunc ℚ)ˣ :=
  zpowersHom _ rationalFunctionVariable

def rationalFunctionShiftAction : Multiplicative ℤ →* MulAut (Multiplicative (RatFunc ℚ)) :=
  (ringUnitAction _).comp rationalFunctionShiftUnits

/-- The group (Y_0) from the detection proposition. -/
abbrev BaseRationalGroup :=
  Multiplicative (RatFunc ℚ) ⋊[rationalFunctionShiftAction] Multiplicative ℤ

theorem rationalExponentialField_shift (n : Multiplicative ℤ) :
    rationalExponentialField (↑(rationalFunctionShiftUnits n) : RatFunc ℚ) =
      rationalSeriesIntoLaurent (PowerSeries.rescale (integerToRationalShift n).toAdd (PowerSeries.exp ℚ)) := by
  let f := (Units.map rationalExponentialField.toMonoidHom).comp rationalFunctionShiftUnits
  let g := (Units.map rationalSeriesIntoLaurent.toMonoidHom).comp
    (rationalExpUnits.comp integerToRationalShift)
  have he : f = g := by
    apply (zpowersHom _).symm.injective
    simpa [f, g, rationalFunctionShiftUnits, integerToRationalShift] using rationalExponentialField_variable
  exact congrArg Units.val (DFunLike.congr_fun he n)

variable {G : Type} [Group G]

private def completionAbelianMap {A : Type} [CommGroup A] (f : G →* A) : Completion G →* A :=
  (QuotientGroup.lift _ f (by
    rw [lowerCentral_natCast_succ, lowerCentralSeries_one]
    exact Abelianization.commutator_subset_ker f)).comp (completionProjection G 1)

@[simp] private theorem completionAbelianMap_unit {A : Type} [CommGroup A] (f : G →* A) (x : G) :
    completionAbelianMap f (completionUnit G x) = f x := rfl

/-- The integral shift map extends through the first abelian quotient of the completion. -/
def baseCompletedShift (f : G →* IntegralWreath) : Completion G →* Multiplicative ℤ :=
  completionAbelianMap (SemidirectProduct.rightHom.comp f)

@[simp] theorem baseCompletedShift_unit (f : G →* IntegralWreath) (x : G) :
    baseCompletedShift f (completionUnit G x) = (f x).right := rfl

theorem surfaceSeriesMap_right_integral [Group.FG G] (f : G →* IntegralWreath) (x : Completion G) :
    (surfaceSeriesMap f 1 1 x).right = integerToRationalShift (baseCompletedShift f x) := by
  have hnil : IsResiduallyNilpotent (Multiplicative ℚ) := by
    apply (isResiduallyNilpotent_iff _).mpr
    apply le_bot_iff.mp
    apply (iInf_le _ 1).trans
    rw [lowerCentralSeries_one, ← MonoidHom.ker_id]
    exact Abelianization.commutator_subset_ker (MonoidHom.id _)
  have h : SemidirectProduct.rightHom.comp (surfaceSeriesMap f 1 1) =
      integerToRationalShift.comp (baseCompletedShift f) := by
    apply hom_ext_of_abelianization_surjective_residuallyNilpotent (completionUnit G)
      (completionUnit_abelianization_surjective G) hnil
    apply MonoidHom.ext
    intro a
    simp only [MonoidHom.comp_apply, baseCompletedShift_unit, surfaceSeriesMap_unit]
    change Multiplicative.ofAdd (((f a).right.toAdd : ℚ) * 1) =
      Multiplicative.ofAdd ((f a).right.toAdd : ℚ)
    rw [mul_one]
  exact DFunLike.congr_fun h x

local instance : Algebra (RatFunc ℚ) RationalLaurentField := rationalExponentialAlgebra

/-- Applying a rational-function-linear form to the lamp coordinate gives a homomorphism
from the completion to (Y_0). -/
def baseRationalDetection [Group.FG G] (f : G →* IntegralWreath)
    (μ : RationalLaurentField →ₗ[RatFunc ℚ] RatFunc ℚ) : Completion G →* BaseRationalGroup where
  toFun x := ⟨Multiplicative.ofAdd (μ (rationalSeriesIntoLaurent (surfaceSeriesMap f 1 1 x).left.toAdd)),
    baseCompletedShift f x⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change μ (rationalSeriesIntoLaurent (surfaceSeriesMap f 1 1 1).left.toAdd) = 0
      rw [map_one]
      change μ (rationalSeriesIntoLaurent 0) = 0
      simp
    · exact map_one (baseCompletedShift f)
  map_mul' x y := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change μ (rationalSeriesIntoLaurent (surfaceSeriesMap f 1 1 (x * y)).left.toAdd) =
        μ (rationalSeriesIntoLaurent (surfaceSeriesMap f 1 1 x).left.toAdd) +
          (↑(rationalFunctionShiftUnits (baseCompletedShift f x)) : RatFunc ℚ) *
            μ (rationalSeriesIntoLaurent (surfaceSeriesMap f 1 1 y).left.toAdd)
      rw [map_mul (surfaceSeriesMap f 1 1), SemidirectProduct.mul_left, toAdd_mul,
        rationalExponentialAction_apply, surfaceSeriesMap_right_integral, map_add, map_mul, map_add,
        ← rationalExponentialField_shift]
      congr 1
      exact μ.map_smul _ _
    · exact map_mul (baseCompletedShift f) x y

theorem baseRationalDetection_apply_of_series [Group.FG G] (f : G →* IntegralWreath)
    (μ : RationalLaurentField →ₗ[RatFunc ℚ] RatFunc ℚ) (x : Completion G)
    (P : PowerSeries ℚ) (n : Multiplicative ℤ)
    (h : surfaceSeriesMap f 1 1 x = ⟨Multiplicative.ofAdd P, integerToRationalShift n⟩) :
    baseRationalDetection f μ x = ⟨Multiplicative.ofAdd (μ (rationalSeriesIntoLaurent P)), n⟩ := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (μ (rationalSeriesIntoLaurent (surfaceSeriesMap f 1 1 x).left.toAdd)) = _
    rw [h]
    rfl
  · apply integerToRationalShift_injective
    change integerToRationalShift (baseCompletedShift f x) = integerToRationalShift n
    rw [← surfaceSeriesMap_right_integral, h]

/-- A linear form killing (1) kills every integral Laurent lamp. -/
theorem rationalExponentialField_lamp_eq_zero
    (μ : RationalLaurentField →ₗ[RatFunc ℚ] RatFunc ℚ) (hμ : μ 1 = 0)
    (P : LaurentPolynomial ℤ) : μ (rationalSeriesIntoLaurent (rationalLampEvaluation 1 P)) = 0 := by
  rw [← rationalExponentialField_lamp]
  have h : rationalExponentialField (rationalFunctionLampEvaluation P) =
      rationalFunctionLampEvaluation P • (1 : RationalLaurentField) := by
    change rationalExponentialField (rationalFunctionLampEvaluation P) =
      rationalExponentialField (rationalFunctionLampEvaluation P) * 1
    rw [mul_one]
  rw [h, map_smul, hμ, smul_zero]

theorem baseRationalDetection_unit [Group.FG G] (f : G →* IntegralWreath)
    (μ : RationalLaurentField →ₗ[RatFunc ℚ] RatFunc ℚ) (hμ : μ 1 = 0) (x : G) :
    baseRationalDetection f μ (completionUnit G x) = SemidirectProduct.inr (f x).right := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    change μ (rationalSeriesIntoLaurent (surfaceSeriesMap f 1 1 (completionUnit G x)).left.toAdd) = 0
    rw [surfaceSeriesMap_unit]
    change μ (rationalSeriesIntoLaurent (PowerSeries.C 1 *
      rationalLampEvaluation 1 (lampLaurent (f x).left.toAdd))) = 0
    rw [map_one, one_mul]
    exact rationalExponentialField_lamp_eq_zero μ hμ _
  · rfl

end
end HZFormalization
