import HZFormalization.InsertionScalarAction
import HZFormalization.InsertionScalarEvaluation

/-! # Torsion freeness and evaluation injectivity in the scalar insertion module -/

namespace HZFormalization

open scoped TensorProduct BigOperators

noncomputable section

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 180000

variable (C : OreTowerStage.{0})

local notation "S" => MonoidAlgebra ℚ C.successor.carrier
local notation "U" => InsertionModule C ℚ

private theorem insertionScalarDegreeTerm_eq_zero_of_symbol (m k : ℕ) (hk : k ≤ m) (x : U) (a : S)
    (h : insertionSymbolFamily C k a = 0) : insertionScalarDegreeTerm C m k x a = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [insertionScalarDegreeTerm_eq_shuffle, h, map_zero]

private theorem insertionScalarDegreeTerm_eq_zero_of_input (m k : ℕ) (hk : k ≤ m) (x : U) (a : S)
    (h : x (m - k) = 0) : insertionScalarDegreeTerm C m k x a = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at h
  rw [insertionScalarDegreeTerm_eq_shuffle, h, map_zero, insertionShuffleFamilyLinear_apply]
  simp [insertionDistinguishedShuffle]

/-- The first surviving homogeneous component of the action is exactly (6.7). -/
theorem insertionScalarActionCoefficient_eq_firstShuffle (n d : ℕ) (x : U) (a : S)
    (hx : ∀ j < n, x j = 0) (ha : ∀ k < d, insertionSymbolFamily C k a = 0) :
    insertionScalarActionCoefficient C (n + d) x a =
      insertionShuffleFamilyLinear C n d (insertionScalarCoefficient C n (x n)) (insertionSymbolFamily C d a) := by
  rw [insertionScalarActionCoefficient_eq_sum, Finset.sum_eq_single d]
  · exact insertionScalarDegreeTerm_eq_shuffle C n d x a
  · intro k hk hkd
    have hle : k ≤ n + d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rcases lt_or_gt_of_ne hkd with hlt | hgt
    · exact insertionScalarDegreeTerm_eq_zero_of_symbol C _ _ hle x a (ha _ hlt)
    · exact insertionScalarDegreeTerm_eq_zero_of_input C _ _ hle x a (hx _ (by omega))
  · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim

private theorem exists_least_witness (P : ℕ → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k < n, ¬ P k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩

/-- The action of every nonzero successor-group coefficient on the scalar module is injective at zero. -/
theorem insertionScalarRepresentation_ne_zero (a : S) (ha : a ≠ 0) (x : U) (hx : x ≠ 0) :
    insertionSuccessorRepresentation C ℚ a x ≠ 0 := by
  classical
  have he : ∃ n, x n ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨n, hn₀, hX⟩ := exists_least_witness (fun j => x j ≠ 0) he
  obtain ⟨d, hd, hA⟩ := exists_least_witness (fun k => insertionSymbolFamily C k a ≠ 0)
    (exists_nonzero_insertionSymbolFamily C a ha)
  have hn : insertionScalarCoefficient C n (x n) ≠ 0 := fun h =>
    hn₀ ((insertionScalarCoefficient_injective C n) (h.trans (insertionScalarCoefficient C n).map_zero.symm))
  have hsmallX (j : ℕ) (hj : j < n) : x j = 0 := Classical.not_not.mp (hX j hj)
  have hsmallA (k : ℕ) (hk : k < d) : insertionSymbolFamily C k a = 0 := Classical.not_not.mp (hA k hk)
  have hcoef : insertionScalarActionCoefficient C (n + d) x a ≠ 0 := by
    rw [insertionScalarActionCoefficient_eq_firstShuffle C n d x a hsmallX hsmallA,
      insertionShuffleFamilyLinear_apply]
    exact insertionDistinguishedShuffle_sum_ne_zero C.carrier _ hd _ hn
  intro hzero
  apply hcoef
  change insertionScalarCoefficient C (n + d) (insertionSuccessorRepresentation C ℚ a x (n + d)) = 0
  rw [hzero, Pi.zero_apply, map_zero]

theorem insertionScalarEvaluation_injective : Function.Injective (insertionScalarEvaluation C) := by
  apply (injective_iff_map_eq_zero (insertionScalarEvaluation C)).mpr
  intro a ha
  by_contra h
  exact insertionScalarRepresentation_ne_zero C a h (insertionScalarUnit C) (insertionScalarUnit_ne_zero C) ha

end
end HZFormalization
