import HZFormalization.WreathLaurent

/-! # Leading lamp coefficients for the surface relation -/

namespace HZFormalization

open scoped commutatorElement

/-- Each augmentation layer has a unique integral leading coefficient. -/
theorem existsUnique_wreath_lamp_leading_coefficient {n : ℕ} {p : LaurentPolynomial ℤ}
    (hp : p ∈ wreathAugmentationIdeal ^ n) :
    ∃! c : ℤ, p - wreathAugmentGenerator ^ n * LaurentPolynomial.C c ∈
      wreathAugmentationIdeal ^ (n + 1) := by
  have hpow : wreathAugmentationIdeal ^ n = Ideal.span {wreathAugmentGenerator ^ n} :=
    Ideal.span_singleton_pow _ _
  rw [hpow, Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  have hs : wreathAugmentationIdeal ^ (n + 1) =
      Ideal.span {wreathAugmentGenerator ^ n} * wreathAugmentationIdeal := by
    rw [pow_succ, hpow]
  have hmem (c : ℤ) : wreathAugmentGenerator ^ n * q -
      wreathAugmentGenerator ^ n * LaurentPolynomial.C c ∈ wreathAugmentationIdeal ^ (n + 1) ↔
      wreathAugmentation q = c := by
    rw [← mul_sub, hs, Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨s, hs, heq⟩
      have heq' := mul_left_cancel₀ (pow_ne_zero n wreathAugmentGenerator_ne_zero) heq
      rw [heq', wreathAugmentationIdeal_eq_ker, RingHom.mem_ker, map_sub, wreathAugmentation_C,
        sub_eq_zero] at hs
      exact hs
    · intro h
      refine ⟨q - LaurentPolynomial.C c, ?_, rfl⟩
      rw [wreathAugmentationIdeal_eq_ker, RingHom.mem_ker, map_sub, wreathAugmentation_C, h, sub_self]
  exact ⟨wreathAugmentation q, (hmem _).mpr rfl, fun c hc => ((hmem c).mp hc).symm⟩

/-- Right Engel commutators, with the zeroth term equal to the starting element. -/
def rightEngel {G : Type*} [Group G] (a b : G) : ℕ → G
  | 0 => a
  | n + 1 => ⁅rightEngel a b n, b⁆

@[simp] theorem map_rightEngel {G H : Type*} [Group G] [Group H]
    (f : G →* H) (a b : G) (n : ℕ) : f (rightEngel a b n) = rightEngel (f a) (f b) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rightEngel, map_commutatorElement, ih]

theorem rightEngel_mem_lowerCentralSeries {G : Type*} [Group G] (a b : G) (n : ℕ) :
    rightEngel a b n ∈ lowerCentralSeries G n := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top b)

@[simp] theorem wreath_commutator_right (a b : IntegralWreath) : ⁅a, b⁆.right = 1 := by
  change SemidirectProduct.rightHom (φ := lampShift) ⁅a, b⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

/-- With mathlib's commutator convention, the shift on the right multiplies the lamp by
one minus the Laurent variable. -/
theorem wreath_commutator_shift_right (g : IntegralWreath) (hg : g.right = 1) :
    lampLaurent ⁅g, wreathShift⁆.left.toAdd =
      (-wreathAugmentGenerator) * lampLaurent g.left.toAdd := by
  have h := wreath_commutator_shift_left g hg
  rw [← commutatorElement_inv g wreathShift] at h
  simp only [SemidirectProduct.inv_left, wreath_commutator_right, inv_one, map_one,
    MulAut.one_apply] at h
  change lampLaurent (-⁅g, wreathShift⁆.left.toAdd) = _ at h
  rw [map_neg] at h
  simp only [neg_mul, ← h, neg_neg]

@[simp] theorem wreath_rightEngel_right (n : ℕ) :
    (rightEngel wreathLamp wreathShift n).right = 1 := by
  cases n with
  | zero => rfl
  | succ n => exact wreath_commutator_right _ _

/-- The iterated commutators used in the surface relation give the powers of the augmentation
generator, with the sign set by the commutator convention. -/
theorem wreath_rightEngel_lampLaurent (n : ℕ) :
    lampLaurent (rightEngel wreathLamp wreathShift n).left.toAdd =
      (-wreathAugmentGenerator) ^ n := by
  induction n with
  | zero =>
    change lampLaurent (Finsupp.single 0 1) = _
    rw [lampLaurent_single, LaurentPolynomial.single_zero_one_eq_one, pow_zero]
  | succ n ih =>
    rw [rightEngel, wreath_commutator_shift_right _ (wreath_rightEngel_right n), ih, pow_succ']

end HZFormalization
