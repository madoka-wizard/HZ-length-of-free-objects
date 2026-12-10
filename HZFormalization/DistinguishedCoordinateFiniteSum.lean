import HZFormalization.DistinguishedCoordinateComparison
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # First-term arithmetic for the two finite sums of the insertion comparison -/

namespace HZFormalization

open scoped BigOperators

noncomputable section

variable (G I : Type*) [Group G] [IsSolvable G] [UniqueProds G]
  [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

local notation "D" => GroupPowerFraction G I
local notation "F" => GroupPowerFraction G (Option I)
local notation "term" => distinguishedCoordinateTerm G I

/-- First coefficients add on a common exponent if every nonempty partial coefficient sum is nonzero. -/
theorem distinguishedCoordinateTerm_sum_same {ι : Type*} (s : Finset ι) (f : ι → F) (b : ι → Dˣ) (g : G)
    (hs : s.Nonempty) (h : ∀ i ∈ s, term (f i) = ((g, b i) : G × Dˣ))
    (hn : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (b i : D)) ≠ 0) :
    ∃ a : Dˣ, (a : D) = ∑ i ∈ s, (b i : D) ∧ term (∑ i ∈ s, f i) = ((g, a) : G × Dˣ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    by_cases he : s.Nonempty
    · have hsub : s ⊆ insert i s := Finset.subset_insert _ _
      obtain ⟨a, ha, hta⟩ := ih he (fun j hj => h j (hsub hj))
        (fun t ht hte => hn t (ht.trans hsub) hte)
      have hne : (b i : D) + (a : D) ≠ 0 := by
        rw [ha]
        simpa only [Finset.sum_insert hi] using hn (insert i s) (fun _ hmem => hmem) hs
      refine ⟨Units.mk0 _ hne, ?_, ?_⟩
      · change (b i : D) + (a : D) = _
        rw [ha, Finset.sum_insert hi]
      · rw [Finset.sum_insert hi]
        exact distinguishedCoordinateTerm_add_same G (h i (Finset.mem_insert_self _ _)) hta hne
    · have heq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      subst s
      exact ⟨b i, by simp, by simpa using h i (Finset.mem_insert_self _ _)⟩

private theorem distinguishedCoordinateTerm_add_sum_of_lt {ι : Type*} (s : Finset ι) (f : ι → F)
    (x : F) (g : G) (a : Dˣ) (hx : term x = ((g, a) : G × Dˣ))
    (h : ∀ i ∈ s, ∃ k : G, ∃ b : Dˣ, g < k ∧ term (f i) = ((k, b) : G × Dˣ)) :
    term (x + ∑ i ∈ s, f i) = ((g, a) : G × Dˣ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero] using hx
  | @insert i s hi ih =>
    obtain ⟨k, b, hlt, hki⟩ := h i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, add_comm (f i), ← add_assoc]
    exact distinguishedCoordinateTerm_add_of_lt G
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) hki hlt

/-- A unique least exponent determines the first term of the entire sum. -/
theorem distinguishedCoordinateTerm_sum_unique_min {ι : Type*} (s : Finset ι) (f : ι → F)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (g : G) (a : Dˣ) (hi : term (f i₀) = ((g, a) : G × Dˣ))
    (h : ∀ i ∈ s, i ≠ i₀ → ∃ k : G, ∃ b : Dˣ, g < k ∧ term (f i) = ((k, b) : G × Dˣ)) :
    term (∑ i ∈ s, f i) = ((g, a) : G × Dˣ) := by
  classical
  rw [← Finset.sum_erase_add _ _ hi₀, add_comm]
  exact distinguishedCoordinateTerm_add_sum_of_lt G I (s.erase i₀) f (f i₀) g a hi
    (fun i hmem => h i (Finset.mem_of_mem_erase hmem) (Finset.ne_of_mem_erase hmem))

end
end HZFormalization
