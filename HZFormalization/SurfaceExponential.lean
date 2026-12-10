import HZFormalization.WreathLaurent
import Mathlib.RingTheory.PowerSeries.Exp

/-! # Laurent lamps and the rational exponential semidirect product -/

namespace HZFormalization

noncomputable section

/-- The unit given by the formal exponential at a rational multiple of the variable. -/
def rationalExpUnit (u : ℚ) : (PowerSeries ℚ)ˣ where
  val := PowerSeries.rescale u (PowerSeries.exp ℚ)
  inv := PowerSeries.rescale (-u) (PowerSeries.exp ℚ)
  val_inv := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel]
    simp
  inv_val := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel]
    simp

/-- The exponential sends rational addition to multiplication of formal units. -/
def rationalExpUnits : Multiplicative ℚ →* (PowerSeries ℚ)ˣ where
  toFun u := rationalExpUnit u.toAdd
  map_one' := by
    apply Units.ext
    change PowerSeries.rescale 0 (PowerSeries.exp ℚ) = 1
    simp
  map_mul' u v := by
    apply Units.ext
    exact (PowerSeries.exp_mul_exp_eq_exp_add u.toAdd v.toAdd).symm

/-- Left multiplication by ring units, acting on the additive group. -/
def ringUnitAction (R : Type*) [Ring R] : Rˣ →* MulAut (Multiplicative R) where
  toFun u :=
    { toFun := fun p => Multiplicative.ofAdd ((u : R) * p.toAdd)
      invFun := fun p => Multiplicative.ofAdd ((↑u⁻¹ : R) * p.toAdd)
      left_inv := by intro p; simp [← mul_assoc]
      right_inv := by intro p; simp [← mul_assoc]
      map_mul' := by
        intro p q
        change Multiplicative.ofAdd ((u : R) * (p.toAdd + q.toAdd)) =
          Multiplicative.ofAdd ((u : R) * p.toAdd + (u : R) * q.toAdd)
        rw [mul_add] }
  map_one' := by
    apply MulEquiv.ext
    intro p
    change Multiplicative.ofAdd ((1 : R) * p.toAdd) = p
    simp
  map_mul' u v := by
    apply MulEquiv.ext
    intro p
    change Multiplicative.ofAdd ((↑(u * v) : R) * p.toAdd) =
      Multiplicative.ofAdd ((u : R) * ((v : R) * p.toAdd))
    rw [Units.val_mul, mul_assoc]

/-- The action of rational translation by multiplication by the formal exponential. -/
def rationalExponentialAction : Multiplicative ℚ →* MulAut (Multiplicative (PowerSeries ℚ)) :=
  (ringUnitAction (PowerSeries ℚ)).comp rationalExpUnits

@[simp] theorem rationalExponentialAction_apply (u : Multiplicative ℚ)
    (p : Multiplicative (PowerSeries ℚ)) :
    (rationalExponentialAction u p).toAdd = PowerSeries.rescale u.toAdd (PowerSeries.exp ℚ) * p.toAdd := rfl

/-- The formal-series semidirect product used in the surface relation. -/
abbrev RationalSeriesGroup :=
  Multiplicative (PowerSeries ℚ) ⋊[rationalExponentialAction] Multiplicative ℚ

/-- Evaluate an integral Laurent polynomial at the indicated exponential unit. -/
def rationalLampEvaluation (u : ℚ) : LaurentPolynomial ℤ →+* PowerSeries ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) (rationalExpUnit u)

@[simp] theorem rationalLampEvaluation_C (u : ℚ) (c : ℤ) :
    rationalLampEvaluation u (LaurentPolynomial.C c) = PowerSeries.C (c : ℚ) := by
  rw [rationalLampEvaluation, LaurentPolynomial.eval₂_C]
  exact (map_intCast (PowerSeries.C (R := ℚ)) c).symm

@[simp] theorem rationalLampEvaluation_T (u : ℚ) (n : ℤ) :
    rationalLampEvaluation u (LaurentPolynomial.T n) =
      PowerSeries.rescale ((n : ℚ) * u) (PowerSeries.exp ℚ) := by
  rw [rationalLampEvaluation, LaurentPolynomial.eval₂_T]
  change ((rationalExpUnits (Multiplicative.ofAdd u) ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = _
  rw [← map_zpow]
  change PowerSeries.rescale ((Multiplicative.ofAdd u ^ n).toAdd) (PowerSeries.exp ℚ) = _
  rw [toAdd_zpow, zsmul_eq_mul]
  rfl

@[simp] theorem rationalLampEvaluation_augmentGenerator (u : ℚ) :
    rationalLampEvaluation u wreathAugmentGenerator = PowerSeries.rescale u (PowerSeries.exp ℚ) - 1 := by
  simp [wreathAugmentGenerator]

private theorem rationalLampEvaluation_augment_factor (u : ℚ) :
    ∃ p : PowerSeries ℚ, rationalLampEvaluation u wreathAugmentGenerator = PowerSeries.X * p ∧
      PowerSeries.constantCoeff p = u := by
  let f := rationalLampEvaluation u wreathAugmentGenerator
  let p := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) f
  have hf0 : PowerSeries.constantCoeff f = 0 := by
    simp only [f, rationalLampEvaluation_augmentGenerator, map_sub, map_one]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simp
  refine ⟨p, ?_, ?_⟩
  · simpa only [f, p, hf0, map_zero, add_zero] using PowerSeries.eq_X_mul_shift_add_const f
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (PowerSeries.mk _) = _
    rw [PowerSeries.coeff_mk]
    simp [f, PowerSeries.coeff_rescale]

/-- Evaluation of the nth augmentation power has no coefficients below degree n. -/
theorem coeff_rationalLampEvaluation_eq_zero_of_mem (u : ℚ) {p : LaurentPolynomial ℤ}
    {n k : ℕ} (hp : p ∈ wreathAugmentationIdeal ^ n) (hk : k < n) :
    PowerSeries.coeff k (rationalLampEvaluation u p) = 0 := by
  rw [wreathAugmentationIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨D, hD, _⟩ := rationalLampEvaluation_augment_factor u
  rw [map_mul, map_pow, hD, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt hk)]

/-- Evaluation at the exponential preserves the leading coefficient, up to the specified
power of the exponential scaling parameter. -/
theorem coeff_rationalLampEvaluation_leading (u : ℚ) (n : ℕ) (c : ℤ) :
    PowerSeries.coeff n (rationalLampEvaluation u (wreathAugmentGenerator ^ n * LaurentPolynomial.C c)) =
      u ^ n * (c : ℚ) := by
  obtain ⟨D, hD, hD0⟩ := rationalLampEvaluation_augment_factor u
  rw [map_mul, map_pow, rationalLampEvaluation_C, hD, mul_pow, mul_assoc,
    PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hD0, PowerSeries.constantCoeff_C]

/-- Map a wreath-product element to the exponential model. The first scalar sets the image
of the shift generator. The second scalar sets the image of the lamp at zero. -/
def wreathToRationalSeries (u c : ℚ) : IntegralWreath →* RationalSeriesGroup where
  toFun g := ⟨Multiplicative.ofAdd (PowerSeries.C c * rationalLampEvaluation u (lampLaurent g.left.toAdd)),
    Multiplicative.ofAdd ((g.right.toAdd : ℚ) * u)⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd (PowerSeries.C c * rationalLampEvaluation u (lampLaurent 0)) = 1
      simp
    · change Multiplicative.ofAdd ((0 : ℚ) * u) = 1
      simp
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change PowerSeries.C c * rationalLampEvaluation u
          (lampLaurent (g.left.toAdd + (lampShift g.right h.left).toAdd)) =
        PowerSeries.C c * rationalLampEvaluation u (lampLaurent g.left.toAdd) +
          PowerSeries.rescale ((g.right.toAdd : ℚ) * u) (PowerSeries.exp ℚ) *
            (PowerSeries.C c * rationalLampEvaluation u (lampLaurent h.left.toAdd))
      have hs := lampLaurent_shift g.right h.left.toAdd
      change lampLaurent (lampShift g.right h.left).toAdd = _ at hs
      rw [map_add, map_add, hs, map_mul, rationalLampEvaluation_T, mul_add]
      congr 1
      ac_rfl
    · apply Multiplicative.toAdd.injective
      change ((↑(g.right.toAdd + h.right.toAdd) : ℚ) * u) =
        (g.right.toAdd : ℚ) * u + (h.right.toAdd : ℚ) * u
      rw [Int.cast_add, add_mul]

@[simp] theorem wreathToRationalSeries_lamp (u c : ℚ) :
    wreathToRationalSeries u c wreathLamp =
      ⟨Multiplicative.ofAdd (PowerSeries.C c), 1⟩ := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (PowerSeries.C c * rationalLampEvaluation u
      (lampLaurent (Finsupp.single 0 1))) = _
    rw [lampLaurent_single, LaurentPolynomial.single_zero_one_eq_one, map_one, mul_one]
  · change Multiplicative.ofAdd ((0 : ℚ) * u) = 1
    simp

@[simp] theorem wreathToRationalSeries_shift (u c : ℚ) :
    wreathToRationalSeries u c wreathShift = ⟨1, Multiplicative.ofAdd u⟩ := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (PowerSeries.C c * rationalLampEvaluation u (lampLaurent 0)) = 1
    simp
  · change Multiplicative.ofAdd ((1 : ℚ) * u) = _
    rw [one_mul]

end
end HZFormalization
