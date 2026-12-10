import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Exponentials of degree-raising endomorphisms on graded products -/

namespace HZFormalization.GradedExponential

open scoped BigOperators

noncomputable section

variable (M : ℕ → Type*) [∀ n, AddCommGroup (M n)] [∀ n, Module ℚ (M n)]

/-- Vanishing of all coordinates strictly below the specified degree. -/
def filtration (r : ℕ) : Submodule ℚ (∀ n, M n) where
  carrier := {x | ∀ n < r, x n = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy n hn := by rw [Pi.add_apply, hx n hn, hy n hn, add_zero]
  smul_mem' q _ hx n hn := by rw [Pi.smul_apply, hx n hn, smul_zero]

theorem filtration_antitone : Antitone (filtration M) :=
  fun _ _ hrs _ hx n hn => hx n (hn.trans_le hrs)

/-- Each application of this endomorphism raises the degree filtration by one. -/
def Raises (T : Module.End ℚ (∀ n, M n)) : Prop :=
  ∀ ⦃r x⦄, x ∈ filtration M r → T x ∈ filtration M (r + 1)

theorem Raises.add {S T : Module.End ℚ (∀ n, M n)} (hS : Raises M S) (hT : Raises M T) : Raises M (S + T) :=
  fun _ _ hx => (filtration M _).add_mem (hS hx) (hT hx)

theorem pow_mem_filtration {T : Module.End ℚ (∀ n, M n)} (hT : Raises M T) (x : ∀ n, M n) {r : ℕ}
    (hx : x ∈ filtration M r) (d : ℕ) : (T ^ d) x ∈ filtration M (r + d) := by
  induction d with
  | zero => exact hx
  | succ d ih => simpa only [pow_succ', Module.End.mul_apply] using hT ih

theorem pow_mem_filtration_self {T : Module.End ℚ (∀ n, M n)} (hT : Raises M T) (x : ∀ n, M n) (d : ℕ) :
    (T ^ d) x ∈ filtration M d := by
  simpa only [Nat.zero_add] using pow_mem_filtration M hT x
    (r := 0) (fun n hn => (Nat.not_lt_zero n hn).elim) d

private theorem preserves {T : Module.End ℚ (∀ n, M n)} (hT : Raises M T) (r : ℕ) :
    filtration M r ≤ (filtration M r).comap T :=
  fun _ hx => filtration_antitone M (Nat.le_succ r) (hT hx)

/-- Exponential on a product, computed by a finite sum at each degree. -/
def exp (T : Module.End ℚ (∀ n, M n)) : Module.End ℚ (∀ n, M n) :=
  LinearMap.pi fun n => ∑ k ∈ Finset.range (n + 1),
    (k.factorial : ℚ)⁻¹ • (LinearMap.proj n).comp (T ^ k)

theorem exp_apply (T : Module.End ℚ (∀ n, M n)) (x : ∀ n, M n) (n : ℕ) :
    exp M T x n = ∑ k ∈ Finset.range (n + 1), (k.factorial : ℚ)⁻¹ • ((T ^ k) x) n := by
  simp only [exp, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

@[simp] theorem exp_zero : exp M (0 : Module.End ℚ (∀ n, M n)) = 1 := by
  apply LinearMap.ext
  intro x
  funext n
  rw [exp_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

private abbrev truncation (r : ℕ) := (∀ n, M n) ⧸ filtration M r

private def truncationEnd (r : ℕ) (T : Module.End ℚ (∀ n, M n)) (h : filtration M r ≤ (filtration M r).comap T) :
    Module.End ℚ (truncation M r) :=
  (filtration M r).mapQ (filtration M r) T h

private theorem truncationEnd_pow_mkQ (r : ℕ) (T : Module.End ℚ (∀ n, M n))
    (h : filtration M r ≤ (filtration M r).comap T) (k : ℕ) (x : ∀ n, M n) :
    (truncationEnd M r T h ^ k) ((filtration M r).mkQ x) =
      (filtration M r).mkQ ((T ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', Module.End.mul_apply, ih]
    rfl

private theorem truncationEnd_pow_eq_zero (r : ℕ) {T : Module.End ℚ (∀ n, M n)} (hT : Raises M T) :
    truncationEnd M r T (preserves M hT r) ^ r = 0 := by
  apply (filtration M r).quot_hom_ext
  intro x
  rw [show (Submodule.Quotient.mk x : truncation M r) = (filtration M r).mkQ x from rfl,
    truncationEnd_pow_mkQ, LinearMap.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero (p := filtration M r)).mpr (pow_mem_filtration_self M hT x r)

private theorem truncationEnd_add (r : ℕ) {S T : Module.End ℚ (∀ n, M n)} (hS : Raises M S) (hT : Raises M T) :
    truncationEnd M r (S + T) (preserves M (hS.add M hT) r) =
      truncationEnd M r S (preserves M hS r) + truncationEnd M r T (preserves M hT r) := by
  apply (filtration M r).quot_hom_ext
  intro x
  exact map_add (filtration M r).mkQ (S x) (T x)

private theorem truncationEnd_commute (r : ℕ) {S T : Module.End ℚ (∀ n, M n)} (hS : Raises M S) (hT : Raises M T)
    (hST : Commute S T) :
    Commute (truncationEnd M r S (preserves M hS r)) (truncationEnd M r T (preserves M hT r)) := by
  apply (filtration M r).quot_hom_ext
  intro x
  exact congrArg (filtration M r).mkQ (DFunLike.congr_fun hST.eq x)

private theorem exp_mkQ (r : ℕ) {T : Module.End ℚ (∀ n, M n)} (hT : Raises M T) (x : ∀ n, M n) :
    (filtration M r).mkQ (exp M T x) =
      IsNilpotent.exp (truncationEnd M r T (preserves M hT r)) ((filtration M r).mkQ x) := by
  let f (k : ℕ) : ∀ n, M n := (k.factorial : ℚ)⁻¹ • (T ^ k) x
  let s := ∑ k ∈ Finset.range r, f k
  have hs (n : ℕ) (hn : n < r) : exp M T x n = s n := by
    rw [exp_apply]
    change (∑ k ∈ Finset.range (n + 1), f k n) = s n
    rw [show s n = ∑ k ∈ Finset.range r, f k n from Finset.sum_apply n _ _]
    apply Finset.sum_subset (Finset.range_mono hn)
    intro k _ hk
    have hnk : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    change (k.factorial : ℚ)⁻¹ • ((T ^ k) x) n = 0
    rw [pow_mem_filtration_self M hT x k n hnk, smul_zero]
  have hq : (filtration M r).mkQ (exp M T x) = (filtration M r).mkQ s :=
    (Submodule.Quotient.eq _).mpr (fun n hn => by rw [Pi.sub_apply, hs n hn, sub_self])
  rw [hq, IsNilpotent.exp_eq_sum (truncationEnd_pow_eq_zero M r hT)]
  simp only [s, f, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    truncationEnd_pow_mkQ]

private theorem eq_of_mkQ_eq {x y : ∀ n, M n}
    (h : ∀ r, (filtration M r).mkQ x = (filtration M r).mkQ y) : x = y := by
  funext n
  have hn := (Submodule.Quotient.eq (filtration M (n + 1))).mp (h (n + 1)) n (Nat.lt_succ_self n)
  exact sub_eq_zero.mp hn

/-- The exponential of the sum of commuting degree-raising endomorphisms is the product of their
exponentials. The identity is checked in each nilpotent truncation. -/
theorem exp_add_of_commute {S T : Module.End ℚ (∀ n, M n)} (hS : Raises M S) (hT : Raises M T) (hST : Commute S T) :
    exp M (S + T) = exp M S * exp M T := by
  apply LinearMap.ext
  intro x
  apply eq_of_mkQ_eq M
  intro r
  rw [Module.End.mul_apply, exp_mkQ M r (hS.add M hT), exp_mkQ M r hS, exp_mkQ M r hT,
    truncationEnd_add M r hS hT, IsNilpotent.exp_add_of_commute (truncationEnd_commute M r hS hT hST)
      ⟨r, truncationEnd_pow_eq_zero M r hS⟩ ⟨r, truncationEnd_pow_eq_zero M r hT⟩,
    Module.End.mul_apply]

/-- The exponential acts as the identity in the first possibly nonzero grade. -/
theorem exp_sub_mem_filtration {T : Module.End ℚ (∀ n, M n)} (hT : Raises M T) {r : ℕ}
    {x : ∀ n, M n} (hx : x ∈ filtration M r) :
    exp M T x - x ∈ filtration M (r + 1) := by
  intro n hn
  rw [Pi.sub_apply, exp_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    have hnr : n < r + k := by omega
    rw [pow_mem_filtration M hT x hx k n hnr, smul_zero]
  · simp

theorem exp_apply_eq_self_of_mem_filtration {T : Module.End ℚ (∀ n, M n)} (hT : Raises M T)
    {r : ℕ} {x : ∀ n, M n} (hx : x ∈ filtration M r) : exp M T x r = x r := by
  have h := exp_sub_mem_filtration M hT hx r (Nat.lt_succ_self r)
  exact sub_eq_zero.mp h

end
end HZFormalization.GradedExponential