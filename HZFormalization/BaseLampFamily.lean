import HZFormalization.SurfaceComparison

/-! # Lifting integral lamp series to the completion -/

namespace HZFormalization

noncomputable section

variable {G : Type*} [Group G]

/-- The finite product of powered Engel commutators producing an integral lamp series. -/
def baseLampApproximation (b a : G) (c : ℕ → ℤ) : ℕ → G
  | 0 => 1
  | n + 1 => baseLampApproximation b a c n * (rightEngel b a (n + 1)) ^ ((-1 : ℤ) ^ (n + 1) * c n)

theorem baseLampApproximation_step (b a : G) (c : ℕ → ℤ) (n : ℕ) :
    baseLampApproximation b a c (n + 1) * (baseLampApproximation b a c n)⁻¹ ∈ lowerCentralSeries G n := by
  rw [baseLampApproximation]
  apply (lowerCentralSeries G n).normal_of_characteristic.conj_mem
  exact (lowerCentralSeries G n).zpow_mem
    (lowerCentralSeries_antitone (Nat.le_succ n) (rightEngel_mem_lowerCentralSeries b a (n + 1))) _

/-- The elements called `u_f` in the base of the induction. -/
def baseLampLift (b a : G) (c : ℕ → ℤ) : Completion G :=
  completionOfCorrections (baseLampApproximation b a c) (baseLampApproximation_step b a c)

/-- Partial sums of a series with integral coefficients in the augmentation coordinate. -/
def baseLampLaurent (c : ℕ → ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  ∑ i ∈ Finset.range n, wreathAugmentGenerator ^ (i + 1) * LaurentPolynomial.C (c i)

theorem baseLampLaurent_succ (c : ℕ → ℤ) (n : ℕ) :
    baseLampLaurent c (n + 1) = baseLampLaurent c n +
      wreathAugmentGenerator ^ (n + 1) * LaurentPolynomial.C (c n) := Finset.sum_range_succ _ _

private theorem wreath_lamp_mul {x y : IntegralWreath} (hx : x.right = 1) :
    lampLaurent (x * y).left.toAdd = lampLaurent x.left.toAdd + lampLaurent y.left.toAdd := by
  rw [SemidirectProduct.mul_left, hx, map_one, MulAut.one_apply, toAdd_mul, map_add]

private theorem wreath_lamp_zpow {g : IntegralWreath} (hg : g.right = 1) (z : ℤ) :
    lampLaurent (g ^ z).left.toAdd = z • lampLaurent g.left.toAdd := by
  have h : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hg
  conv_lhs => rw [h, ← map_zpow]
  change lampLaurent (g.left ^ z).toAdd = z • lampLaurent g.left.toAdd
  rw [toAdd_zpow, map_zsmul]

private theorem baseLampApproximation_wreath_right (c : ℕ → ℤ) (n : ℕ) :
    (baseLampApproximation wreathLamp wreathShift c n).right = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change SemidirectProduct.rightHom (φ := lampShift)
      (baseLampApproximation wreathLamp wreathShift c n *
        rightEngel wreathLamp wreathShift (n + 1) ^ ((-1 : ℤ) ^ (n + 1) * c n)) = 1
    rw [map_mul, map_zpow]
    change (baseLampApproximation wreathLamp wreathShift c n).right *
      (rightEngel wreathLamp wreathShift (n + 1)).right ^ ((-1 : ℤ) ^ (n + 1) * c n) = 1
    simp [ih]

private theorem baseLampApproximation_wreath_left (c : ℕ → ℤ) (n : ℕ) :
    lampLaurent (baseLampApproximation wreathLamp wreathShift c n).left.toAdd = baseLampLaurent c n := by
  induction n with
  | zero => simp [baseLampApproximation, baseLampLaurent]
  | succ n ih =>
    rw [baseLampApproximation, wreath_lamp_mul (baseLampApproximation_wreath_right c n), ih,
      wreath_lamp_zpow (wreath_rightEngel_right _), wreath_rightEngel_lampLaurent, baseLampLaurent_succ]
    congr 1
    rw [zsmul_eq_mul, neg_eq_neg_one_mul wreathAugmentGenerator, mul_pow, Int.cast_mul, Int.cast_pow]
    have h : (-1 : LaurentPolynomial ℤ) ^ (n + 1) * (-1 : LaurentPolynomial ℤ) ^ (n + 1) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have hc : (↑(c n) : LaurentPolynomial ℤ) = LaurentPolynomial.C (c n) :=
      (map_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) (c n)).symm
    rw [Int.cast_neg, Int.cast_one, hc]
    calc
      _ = ((-1 : LaurentPolynomial ℤ) ^ (n + 1) * (-1 : LaurentPolynomial ℤ) ^ (n + 1)) *
          (wreathAugmentGenerator ^ (n + 1) * LaurentPolynomial.C (c n)) := by ac_rfl
      _ = _ := by rw [h, one_mul]

private theorem map_baseLampApproximation (f : G →* IntegralWreath) (b a : G) (c : ℕ → ℤ) (n : ℕ) :
    f (baseLampApproximation b a c n) = baseLampApproximation (f b) (f a) c n := by
  induction n with
  | zero => exact map_one f
  | succ n ih => rw [baseLampApproximation, baseLampApproximation, map_mul, map_zpow, map_rightEngel, ih]

/-- The augmentation-coordinate integral series, realized in the exponential coordinate. -/
def baseLampSeries (c : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => PowerSeries.coeff k (rationalLampEvaluation 1 (baseLampLaurent c (k + 1)))

theorem baseLampSeries_injective : Function.Injective baseLampSeries := by
  intro c d h
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hpre : baseLampLaurent c k = baseLampLaurent d k := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi)]
    have hvanish (a : ℤ) :
        PowerSeries.coeff (k + 1)
          (rationalLampEvaluation 1 (wreathAugmentGenerator ^ (k + 1 + 1) * LaurentPolynomial.C a)) = 0 := by
      apply coeff_rationalLampEvaluation_eq_zero_of_mem 1 (n := k + 1 + 1)
      · rw [wreathAugmentationIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      · omega
    have hcoeff := congrArg (PowerSeries.coeff (k + 1)) h
    simp only [baseLampSeries, PowerSeries.coeff_mk, baseLampLaurent_succ c (k + 1),
      baseLampLaurent_succ d (k + 1), map_add, hvanish, add_zero, baseLampLaurent_succ c k,
      baseLampLaurent_succ d k, hpre, coeff_rationalLampEvaluation_leading, one_pow, one_mul] at hcoeff
    exact Int.cast_injective (add_left_cancel hcoeff)

/-- Every integral lamp series with zero constant coefficient has the required lift, using
the specified preimages of the lamp and shift in the original group. -/
theorem surfaceSeriesMap_baseLampLift (f : G →* IntegralWreath) (b a : G)
    (hb : f b = wreathLamp) (ha : f a = wreathShift) (c : ℕ → ℤ) :
    surfaceSeriesMap f 1 1 (baseLampLift b a c) = ⟨Multiplicative.ofAdd (baseLampSeries c), 1⟩ := by
  have hproj (n : ℕ) :
      completionProjection IntegralWreath n
        (completionUnit IntegralWreath (baseLampApproximation wreathLamp wreathShift c n)) =
        completionProjection IntegralWreath n (completionMap f (baseLampLift b a c)) := by
    rw [← hb, ← ha, ← map_baseLampApproximation, ← completionMap_unit, completionProjection_map,
      completionProjection_map, baseLampLift, completionProjection_ofCorrections]
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    ext k
    change PowerSeries.coeff k
      (completionWreathToRationalSeries 1 1 (completionMap f (baseLampLift b a c))).left.toAdd =
      PowerSeries.coeff k (baseLampSeries c)
    rw [(completionWreathToRationalSeries_observe 1 1 _ (Nat.zero_lt_succ k) (hproj (k + 1))).2 k
      (Nat.lt_succ_self k), baseLampSeries, PowerSeries.coeff_mk]
    change PowerSeries.coeff k (PowerSeries.C 1 * rationalLampEvaluation 1
      (lampLaurent (baseLampApproximation wreathLamp wreathShift c (k + 1)).left.toAdd)) = _
    rw [map_one, one_mul, baseLampApproximation_wreath_left]
  · change (completionWreathToRationalSeries 1 1 (completionMap f (baseLampLift b a c))).right = 1
    rw [(completionWreathToRationalSeries_observe 1 1 _ Nat.zero_lt_one (hproj 1)).1]
    change Multiplicative.ofAdd (((baseLampApproximation wreathLamp wreathShift c 1).right.toAdd : ℚ) * 1) = 1
    simp [baseLampApproximation_wreath_right]

/-- The base comparison supplies an uncountable family of liftable lamps. -/
theorem exists_uncountable_base_lamps (f : G →* IntegralWreath) (b a : G)
    (hb : f b = wreathLamp) (ha : f a = wreathShift) :
    ∃ S : Set (PowerSeries ℚ), ¬ S.Countable ∧ ∀ P ∈ S, ∃ z : Completion G,
      surfaceSeriesMap f 1 1 z = ⟨Multiplicative.ofAdd P, 1⟩ := by
  refine ⟨Set.range baseLampSeries, ?_, ?_⟩
  · have h : Uncountable (ℕ → ℤ) := by
      rw [uncountable_iff_forall_not_surjective]
      intro t ht
      obtain ⟨n, hn⟩ := ht fun i => t i i + 1
      have h := congrFun hn n
      omega
    letI : Uncountable (ℕ → ℤ) := h
    let embedding : (ℕ → ℤ) → Set.range baseLampSeries := fun c => ⟨baseLampSeries c, c, rfl⟩
    have hi : Function.Injective embedding := fun c d hcd => baseLampSeries_injective (congrArg Subtype.val hcd)
    letI : Uncountable (Set.range baseLampSeries) := hi.uncountable
    exact not_countable
  · rintro _ ⟨c, rfl⟩
    exact ⟨baseLampLift b a c, surfaceSeriesMap_baseLampLift f b a hb ha c⟩

end
end HZFormalization
