import HZFormalization.SurfaceExponential
import HZFormalization.SurfaceRelation

/-! # The exponential lamp map on pronilpotent completions -/

namespace HZFormalization

noncomputable section

private theorem projected_mul_inv_mem {G : Type*} [Group G] (n : ℕ) {g h : G}
    (heq : completionProjection G n (completionUnit G g) =
      completionProjection G n (completionUnit G h)) : g * h⁻¹ ∈ lowerCentralSeries G n := by
  let p := (completionProjection G n).comp (completionUnit G)
  change p g = p h at heq
  apply (completionProjection_unit_eq_one_iff n _).mp
  change p (g * h⁻¹) = 1
  rw [map_mul, map_inv, heq, mul_inv_cancel]

private theorem semidirect_mul_inv_left_of_right_eq {A B : Type*} [Group A] [Group B]
    {φ : B →* MulAut A} (g h : A ⋊[φ] B) (heq : g.right = h.right) :
    (g * h⁻¹).left = g.left * h.left⁻¹ := by
  rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, heq, ← MulAut.mul_apply,
    ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

/-- Equality in the nth positive quotient preserves the shift and all lamp coefficients of
lower degree after evaluating at the formal exponential. -/
theorem wreathToRationalSeries_finite_eq (u c : ℚ) {n : ℕ} (hn : 0 < n) {g h : IntegralWreath}
    (heq : completionProjection IntegralWreath n (completionUnit IntegralWreath g) =
      completionProjection IntegralWreath n (completionUnit IntegralWreath h)) :
    (wreathToRationalSeries u c g).right = (wreathToRationalSeries u c h).right ∧
      ∀ k < n, PowerSeries.coeff k (wreathToRationalSeries u c g).left.toAdd =
        PowerSeries.coeff k (wreathToRationalSeries u c h).left.toAdd := by
  have hmem := projected_mul_inv_mem n heq
  obtain ⟨hr, hp⟩ := (wreath_mem_lowerCentralSeries_iff hn _).mp hmem
  rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right] at hr
  have hright := mul_inv_eq_one.mp hr
  constructor
  · change Multiplicative.ofAdd ((g.right.toAdd : ℚ) * u) =
      Multiplicative.ofAdd ((h.right.toAdd : ℚ) * u)
    rw [hright]
  · intro k hk
    rw [semidirect_mul_inv_left_of_right_eq g h hright] at hp
    change lampLaurent (g.left.toAdd + -h.left.toAdd) ∈ wreathAugmentationIdeal ^ n at hp
    rw [← sub_eq_add_neg, map_sub] at hp
    have hz := coeff_rationalLampEvaluation_eq_zero_of_mem u hp hk
    rw [map_sub, map_sub, sub_eq_zero] at hz
    change PowerSeries.coeff k (PowerSeries.C c * rationalLampEvaluation u (lampLaurent g.left.toAdd)) =
      PowerSeries.coeff k (PowerSeries.C c * rationalLampEvaluation u (lampLaurent h.left.toAdd))
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hz]

private def wreathRepresentative (z : Completion IntegralWreath) (n : ℕ) : IntegralWreath :=
  Classical.choose (QuotientGroup.mk'_surjective _ (completionProjection IntegralWreath n z))

@[simp] private theorem wreathRepresentative_spec (z : Completion IntegralWreath) (n : ℕ) :
    completionProjection IntegralWreath n (completionUnit IntegralWreath (wreathRepresentative z n)) =
      completionProjection IntegralWreath n z :=
  Classical.choose_spec (QuotientGroup.mk'_surjective _ (completionProjection IntegralWreath n z))

private def completionWreathSeriesValue (u c : ℚ) (z : Completion IntegralWreath) : RationalSeriesGroup :=
  ⟨Multiplicative.ofAdd (PowerSeries.mk fun k =>
    PowerSeries.coeff k (wreathToRationalSeries u c (wreathRepresentative z (k + 1))).left.toAdd),
    (wreathToRationalSeries u c (wreathRepresentative z 1)).right⟩

private theorem completionWreathSeriesValue_observe (u c : ℚ) (z : Completion IntegralWreath)
    {n : ℕ} (hn : 0 < n) {g : IntegralWreath}
    (heq : completionProjection IntegralWreath n (completionUnit IntegralWreath g) =
      completionProjection IntegralWreath n z) :
    (completionWreathSeriesValue u c z).right = (wreathToRationalSeries u c g).right ∧
      ∀ k < n, PowerSeries.coeff k (completionWreathSeriesValue u c z).left.toAdd =
        PowerSeries.coeff k (wreathToRationalSeries u c g).left.toAdd := by
  have hearly (i : ℕ) (hi : i ≤ n) :
      completionProjection IntegralWreath i (completionUnit IntegralWreath (wreathRepresentative z i)) =
        completionProjection IntegralWreath i (completionUnit IntegralWreath g) := by
    rw [wreathRepresentative_spec, ← completion_compatible IntegralWreath z hi, ← heq,
      completion_compatible IntegralWreath (completionUnit IntegralWreath g) hi]
  constructor
  · exact (wreathToRationalSeries_finite_eq u c Nat.zero_lt_one (hearly 1 hn)).1
  · intro k hk
    change PowerSeries.coeff k (PowerSeries.mk fun i =>
      PowerSeries.coeff i (wreathToRationalSeries u c (wreathRepresentative z (i + 1))).left.toAdd) = _
    rw [PowerSeries.coeff_mk]
    exact (wreathToRationalSeries_finite_eq u c (Nat.zero_lt_succ k)
      (hearly (k + 1) hk)).2 k (Nat.lt_succ_self k)

private theorem completionWreathSeriesValue_unit (u c : ℚ) (g : IntegralWreath) :
    completionWreathSeriesValue u c (completionUnit IntegralWreath g) = wreathToRationalSeries u c g := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    ext k
    exact (completionWreathSeriesValue_observe u c _ (Nat.zero_lt_succ k) rfl).2 k (Nat.lt_succ_self k)
  · exact (completionWreathSeriesValue_observe u c _ Nat.zero_lt_one rfl).1

private theorem powerSeries_coeff_mul_left_congr (E p q : PowerSeries ℚ) (k : ℕ)
    (h : ∀ i ≤ k, PowerSeries.coeff i p = PowerSeries.coeff i q) :
    PowerSeries.coeff k (E * p) = PowerSeries.coeff k (E * q) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs := Finset.mem_antidiagonal.mp hij
  rw [h ij.2 (by omega)]

private theorem wreathRepresentative_mul_spec (x y : Completion IntegralWreath) (n : ℕ) :
    completionProjection IntegralWreath n (completionUnit IntegralWreath
      (wreathRepresentative x n * wreathRepresentative y n)) =
      completionProjection IntegralWreath n (x * y) := by
  simp only [map_mul, wreathRepresentative_spec]

/-- The exponential homomorphism on the completed wreath product. -/
def completionWreathToRationalSeries (u c : ℚ) : Completion IntegralWreath →* RationalSeriesGroup where
  toFun := completionWreathSeriesValue u c
  map_one' := by simpa only [map_one] using completionWreathSeriesValue_unit u c 1
  map_mul' x y := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      ext k
      let n := k + 1
      have hn : 0 < n := Nat.zero_lt_succ k
      have hx := completionWreathSeriesValue_observe u c x hn (wreathRepresentative_spec x n)
      have hy := completionWreathSeriesValue_observe u c y hn (wreathRepresentative_spec y n)
      have hxy := (completionWreathSeriesValue_observe u c (x * y) hn
        (wreathRepresentative_mul_spec x y n)).2 k (Nat.lt_succ_self k)
      change PowerSeries.coeff k (completionWreathSeriesValue u c (x * y)).left.toAdd =
        PowerSeries.coeff k (completionWreathSeriesValue u c x * completionWreathSeriesValue u c y).left.toAdd
      rw [hxy, map_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_left]
      simp only [toAdd_mul, rationalExponentialAction_apply, map_add]
      rw [hx.1, hx.2 k (Nat.lt_succ_self k)]
      congr 1
      exact powerSeries_coeff_mul_left_congr _ _ _ k fun i hi => (hy.2 i (Nat.lt_succ_of_le hi)).symm
    · have hx := completionWreathSeriesValue_observe u c x Nat.zero_lt_one (wreathRepresentative_spec x 1)
      have hy := completionWreathSeriesValue_observe u c y Nat.zero_lt_one (wreathRepresentative_spec y 1)
      have hxy := (completionWreathSeriesValue_observe u c (x * y) Nat.zero_lt_one
        (wreathRepresentative_mul_spec x y 1)).1
      change (completionWreathSeriesValue u c (x * y)).right =
        (completionWreathSeriesValue u c x * completionWreathSeriesValue u c y).right
      rw [hxy, map_mul, SemidirectProduct.mul_right, SemidirectProduct.mul_right, hx.1, hy.1]

@[simp] theorem completionWreathToRationalSeries_unit (u c : ℚ) (g : IntegralWreath) :
    completionWreathToRationalSeries u c (completionUnit IntegralWreath g) = wreathToRationalSeries u c g :=
  completionWreathSeriesValue_unit u c g

/-- The completed map has the same shift and low coefficients as any finite representative. -/
theorem completionWreathToRationalSeries_observe (u c : ℚ) (z : Completion IntegralWreath)
    {n : ℕ} (hn : 0 < n) {g : IntegralWreath}
    (heq : completionProjection IntegralWreath n (completionUnit IntegralWreath g) =
      completionProjection IntegralWreath n z) :
    (completionWreathToRationalSeries u c z).right = (wreathToRationalSeries u c g).right ∧
      ∀ k < n, PowerSeries.coeff k (completionWreathToRationalSeries u c z).left.toAdd =
        PowerSeries.coeff k (wreathToRationalSeries u c g).left.toAdd :=
  completionWreathSeriesValue_observe u c z hn heq

end
end HZFormalization
