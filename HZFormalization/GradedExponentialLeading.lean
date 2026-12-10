import HZFormalization.GradedProductExponential

/-! # The leading term of powers of an exponential difference -/

namespace HZFormalization.GradedExponential

open scoped BigOperators

noncomputable section

variable (M : ℕ → Type*) [∀ n, AddCommGroup (M n)] [∀ n, Module ℚ (M n)]
variable {T : Module.End ℚ (∀ n, M n)} (hT : Raises M T)

include hT

set_option quotPrecheck false in
local notation "D" => (exp M T - LinearMap.id : Module.End ℚ (∀ n, M n))

theorem raises_exp_sub_id : Raises M D :=
  fun _ _ hx => exp_sub_mem_filtration M hT hx

theorem exp_sub_id_apply_succ {r : ℕ} {x : ∀ n, M n} (hx : x ∈ filtration M r) :
    D x (r + 1) = T x (r + 1) := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, exp_apply,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∑ k ∈ Finset.range r,
      (((k + 1 + 1).factorial : ℚ)⁻¹ • ((T ^ (k + 1 + 1)) x) (r + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [pow_mem_filtration M hT x hx (k + 1 + 1) (r + 1) (by omega), smul_zero]
  rw [hz]
  simp [add_comm]

/-- On its first possibly nonzero coordinate, a power of the exponential
difference agrees with the same power of the degree-raising map. -/
theorem exp_sub_id_pow_apply_degree (x : ∀ n, M n) (i : ℕ) :
    ((D ^ i) x) i = ((T ^ i) x) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ha := pow_mem_filtration_self M (raises_exp_sub_id M hT) x i
    have hb := pow_mem_filtration_self M hT x i
    have hab : (D ^ i) x - (T ^ i) x ∈ filtration M (i + 1) := by
      intro n hn
      rw [Pi.sub_apply, sub_eq_zero]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | rfl
      · rw [ha n hl, hb n hl]
      · exact ih
    have hc := hT hab (i + 1) (Nat.lt_succ_self _)
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at hc
    rw [pow_succ', pow_succ' T, Module.End.mul_apply, Module.End.mul_apply]
    exact (exp_sub_id_apply_succ M hT ha).trans hc

end
end HZFormalization.GradedExponential
