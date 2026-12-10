import HZFormalization.OreAntiInvolution

/-! # Multiplicative leading terms of left Ore fractions -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

variable {R T : Type*} [Ring R] [OreSet R⁰] [GroupWithZero T]

/-- A multiplicative term map extends to left fractions if all denominators have nonzero term. -/
def oreFractionTerm (v : R →*₀ T) (hn : ∀ s : R⁰, v (s : R) ≠ 0) :
    OreFractionDivisionRing R → T :=
  OreLocalization.liftExpand (fun r s => (v (s : R))⁻¹ * v r) (by
    intro r t s ht
    change (v (s : R))⁻¹ * v r = (v (t * (s : R)))⁻¹ * v (t * r)
    apply (eq_inv_mul_iff_mul_eq₀ (hn ⟨t * s, ht⟩)).mpr
    rw [map_mul, map_mul, mul_assoc, mul_inv_cancel_left₀ (hn s)])

@[simp] theorem oreFractionTerm_oreDiv (v : R →*₀ T) (hn : ∀ s : R⁰, v (s : R) ≠ 0)
    (r : R) (s : R⁰) : oreFractionTerm v hn (r /ₒ s) = (v (s : R))⁻¹ * v r := rfl

theorem oreFractionTerm_mul (v : R →*₀ T) (hn : ∀ s : R⁰, v (s : R) ≠ 0)
    (x y : OreFractionDivisionRing R) :
    oreFractionTerm v hn (x * y) = oreFractionTerm v hn x * oreFractionTerm v hn y := by
  induction x using OreLocalization.ind with
  | _ r s =>
    induction y using OreLocalization.ind with
    | _ q t =>
      rw [oreDiv_mul_oreDiv]
      simp only [oreFractionTerm_oreDiv]
      symm
      apply (eq_inv_mul_iff_mul_eq₀ (hn (oreDenom r t * s))).mpr
      calc
        _ = (v (oreDenom r t : R) * v r) * ((v (t : R))⁻¹ * v q) := by
          simp only [Submonoid.coe_mul, map_mul, mul_assoc, mul_inv_cancel_left₀ (hn s)]
        _ = v (oreNum r t * q) := by
          rw [← map_mul, ore_eq, map_mul, mul_assoc, mul_inv_cancel_left₀ (hn t), map_mul]

/-- The extension of the numerator's term map as a multiplicative map with zero. -/
def oreFractionTermHom (v : R →*₀ T) (hn : ∀ s : R⁰, v (s : R) ≠ 0) :
    OreFractionDivisionRing R →*₀ T where
  toFun := oreFractionTerm v hn
  map_zero' := by rw [← zero_oreDiv (1 : R⁰), oreFractionTerm_oreDiv, map_zero, mul_zero]
  map_one' := by rw [OreLocalization.one_def, oreFractionTerm_oreDiv, OneMemClass.coe_one,
    map_one, inv_one, mul_one]
  map_mul' := oreFractionTerm_mul v hn

@[simp] theorem oreFractionTermHom_numerator (v : R →*₀ T) (hn : ∀ s : R⁰, v (s : R) ≠ 0) (r : R) :
    oreFractionTermHom v hn (oreFractionNumerator R r) = v r := by
  change oreFractionTerm v hn (r /ₒ (1 : R⁰)) = _
  rw [oreFractionTerm_oreDiv, OneMemClass.coe_one, map_one, inv_one, one_mul]

end
end HZFormalization
