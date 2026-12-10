import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Abel

/-! # Separation of binary recurrences in a filtered module -/

namespace HZFormalization

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

variable (T : M →ₗ[R] M) (P : ℕ → Submodule R M)
variable (hstep : ∀ n x, x ∈ P n → T x ∈ P (n + 1))

include hstep

/-- A lowering operator moves the whole module into the matching filtration term after
that many applications. -/
theorem binaryRecurrence_pow_mem (hzero : P 0 = ⊤) (n : ℕ) (x : M) :
    (T ^ n) x ∈ P n := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hstep n _ ih

/-- Injectivity on consecutive filtration quotients propagates a nonzero leading term. -/
theorem binaryRecurrence_pow_not_mem (hzero : P 0 = ⊤)
    (hgrade : ∀ n x, x ∈ P n → T x ∈ P (n + 2) → x ∈ P (n + 1))
    (v : M) (hv : v ∉ P 1) (n : ℕ) : (T ^ n) v ∉ P (n + 1) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    intro h
    exact ih (hgrade n _ (binaryRecurrence_pow_mem T P hstep hzero n v) h)

/-- Truncating the backward recurrence leaves a tail in the matching filtration term. -/
theorem binaryRecurrence_approximation (hzero : P 0 = ⊤) (v : M) (ε : ℕ → Bool) (x : ℕ → M)
    (hx : ∀ i, x i = (ε i).toNat • v + T (x (i + 1))) (n : ℕ) :
    x 0 - (∑ i ∈ Finset.range n, (ε i).toNat • (T ^ i) v) ∈ P n := by
  have he (n : ℕ) : x 0 = (∑ i ∈ Finset.range n, (ε i).toNat • (T ^ i) v) + (T ^ n) (x n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        x 0 = _ := ih
        _ = _ := by
          rw [hx n, map_add, map_nsmul, ← Module.End.mul_apply, ← pow_succ, Finset.sum_range_succ, add_assoc]
  rw [he n, add_sub_cancel_left]
  exact binaryRecurrence_pow_mem T P hstep hzero n (x n)

/-- Binary solutions of the backward recurrence are distinguished by their initial values
as soon as each successive leading term of the forcing coefficient is nonzero. -/
theorem binaryRecurrence_initial_injective (hzero : P 0 = ⊤)
    (v : M) (hstrict : ∀ n, (T ^ n) v ∉ P (n + 1))
    (x : (ℕ → Bool) → ℕ → M)
    (hx : ∀ ε n, x ε n = (ε n).toNat • v + T (x ε (n + 1))) :
    Function.Injective fun ε => x ε 0 := by
  intro ε η heq
  change x ε 0 = x η 0 at heq
  have hdiff (n : ℕ) : x ε n - x η n =
      ((ε n).toNat • v - (η n).toNat • v) + T (x ε (n + 1) - x η (n + 1)) := by
    rw [hx ε n, hx η n, map_sub]
    abel
  have hprefix (n : ℕ) (h : ∀ i < n, ε i = η i) :
      x ε 0 - x η 0 = (T ^ n) (x ε n - x η n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), hdiff n, h n (Nat.lt_succ_self n),
        sub_self, zero_add, pow_succ, Module.End.mul_apply]
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 : (T ^ n) (x ε n - x η n) = 0 := by
      rw [← hprefix n ih, heq, sub_self]
    rw [hdiff, map_add, ← Module.End.mul_apply, ← pow_succ] at h0
    have ht : (T ^ (n + 1)) (x ε (n + 1) - x η (n + 1)) ∈ P (n + 1) :=
      binaryRecurrence_pow_mem T P hstep hzero _ _
    have hforcing : (T ^ n) ((ε n).toNat • v - (η n).toNat • v) ∈ P (n + 1) := by
      rw [eq_neg_iff_add_eq_zero.mpr h0]
      exact (P _).neg_mem ht
    cases hε : ε n <;> cases hη : η n
    · rfl
    · exact False.elim (hstrict n (by simpa [hε, hη] using hforcing))
    · exact False.elim (hstrict n (by simpa [hε, hη] using hforcing))
    · rfl

omit hstep

/-- The space of binary sequences is uncountable. -/
theorem binarySequences_uncountable : Uncountable (ℕ → Bool) := by
  rw [uncountable_iff_forall_not_surjective]
  intro f hf
  obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
  have h := congrFun hn n
  cases hvalue : f n n <;> simp [hvalue] at h

end HZFormalization
