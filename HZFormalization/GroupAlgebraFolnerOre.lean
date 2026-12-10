import HZFormalization.GroupAlgebraOreInversion
import HZFormalization.GroupAlgebraSmallProducts
import Mathlib.RingTheory.OreLocalization.OreSet

/-! # The Ore property from finite Følner sets -/

namespace HZFormalization

open scoped Pointwise nonZeroDivisors
open MulOpposite

noncomputable section

variable {C : Type*} [Group C] [DecidableEq C]

/-- The one-sided finite Følner property in the form used in (F2). -/
def HasLeftFolnerSets (C : Type*) [Group C] [DecidableEq C] : Prop :=
  ∀ (T : Finset C) (ε : ℚ), 0 < ε → ∃ S : Finset C, S.Nonempty ∧
    ∀ g ∈ T, (((({g} : Finset C) * S) \ S).card : ℚ) < ε * (S.card : ℚ)

private theorem product_subset_union_boundaries (T S : Finset C) :
    T * S ⊆ S ∪ T.biUnion (fun g => (({g} : Finset C) * S) \ S) := by
  intro x hx
  obtain ⟨g, hg, s, hs, rfl⟩ := Finset.mem_mul.mp hx
  by_cases h : g * s ∈ S
  · exact Finset.mem_union.mpr (Or.inl h)
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨g, hg,
      Finset.mem_sdiff.mpr ⟨Finset.mul_mem_mul (Finset.mem_singleton_self g) hs, h⟩⟩))

/-- The union bound on left boundaries gives the small product-set property. -/
theorem HasLeftFolnerSets.hasSmallLeftProducts (hC : HasLeftFolnerSets C) :
    HasSmallLeftProducts C := by
  intro T
  let ε : ℚ := 1 / ((T.card : ℚ) + 1)
  have hpos : 0 < (T.card : ℚ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  obtain ⟨S, hS, hF⟩ := hC T ε (one_div_pos.mpr hpos)
  let b : C → Finset C := fun g => (({g} : Finset C) * S) \ S
  let U := T.biUnion b
  have hU : (T * S).card ≤ S.card + U.card :=
    (Finset.card_le_card (product_subset_union_boundaries T S)).trans (Finset.card_union_le _ _)
  have hsum : (U.card : ℚ) ≤ ∑ g ∈ T, ((b g).card : ℚ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := T) (t := b))
  have hbound : (∑ g ∈ T, ((b g).card : ℚ)) ≤ ∑ _g ∈ T, ε * (S.card : ℚ) :=
    Finset.sum_le_sum fun g hg => (hF g hg).le
  have hε : (T.card : ℚ) * ε < 1 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_one₀ hpos]
    exact lt_add_of_pos_right _ zero_lt_one
  have hSpos : (0 : ℚ) < S.card := by exact_mod_cast (Finset.card_pos.mpr hS)
  have hlt : (∑ _g ∈ T, ε * (S.card : ℚ)) < S.card := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hε hSpos
  have hUs : U.card < S.card := by exact_mod_cast (lt_of_le_of_lt (hsum.trans hbound) hlt)
  exact ⟨S, hS, by omega⟩

variable [NoZeroDivisors (MonoidAlgebra ℚ C)]

/-- Group inversion reverses the common right multiples from the dimension argument,
giving common left multiples. -/
theorem exists_groupAlgebra_common_left_multiple (hC : HasSmallLeftProducts C)
    {x y : MonoidAlgebra ℚ C} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ u v : MonoidAlgebra ℚ C, u ≠ 0 ∧ v ≠ 0 ∧ u * x = v * y := by
  let σ := fun a : MonoidAlgebra ℚ C => unop (groupAlgebraInversion C a)
  have hσ : Function.Involutive σ := groupAlgebraInversion_involutive C
  have hzero : σ 0 = 0 := by simp [σ]
  have hne (a : MonoidAlgebra ℚ C) (ha : a ≠ 0) : σ a ≠ 0 :=
    fun e => ha (hσ.injective (e.trans hzero.symm))
  have hmul (a b : MonoidAlgebra ℚ C) : σ (a * b) = σ b * σ a := by
    simp only [σ, map_mul, unop_mul]
  obtain ⟨u, v, hu, hv, he⟩ := exists_groupAlgebra_common_right_multiple hC (hne x hx) (hne y hy)
  refine ⟨σ u, σ v, hne u hu, hne v hv, ?_⟩
  simpa only [hmul, hσ x, hσ y] using congrArg σ he

/-- The nonzero elements of the rational group algebra form a left Ore set. -/
@[implicit_reducible]
def groupAlgebraOreSet_of_small_products (hC : HasSmallLeftProducts C) :
    OreLocalization.OreSet (MonoidAlgebra ℚ C)⁰ := by
  apply Classical.choice
  apply OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro r s
  by_cases hr : r = 0
  · exact ⟨0, 1, by simp [hr]⟩
  obtain ⟨u, v, hu, _, he⟩ := exists_groupAlgebra_common_left_multiple hC hr
    (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
  exact ⟨v, ⟨u, mem_nonZeroDivisors_iff_ne_zero.mpr hu⟩, he⟩

/-- The dimension argument also gives the right Ore property, expressed as a left
Ore set in the opposite ring. -/
@[implicit_reducible]
def groupAlgebraOppositeOreSet_of_small_products (hC : HasSmallLeftProducts C) :
    OreLocalization.OreSet ((MonoidAlgebra ℚ C)ᵐᵒᵖ)⁰ := by
  apply Classical.choice
  apply OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro r s
  by_cases hr : r = 0
  · exact ⟨0, 1, by simp [hr]⟩
  have hu : unop r ≠ 0 := fun h => hr (unop_injective (h.trans unop_zero.symm))
  have hs : unop (s : (MonoidAlgebra ℚ C)ᵐᵒᵖ) ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp s.property) (unop_injective (h.trans unop_zero.symm))
  obtain ⟨u, v, hu', _, he⟩ := exists_groupAlgebra_common_right_multiple hC hu hs
  have hop : op u ≠ 0 := fun h => hu' (op_injective (h.trans op_zero.symm))
  exact ⟨op v, ⟨op u, mem_nonZeroDivisors_iff_ne_zero.mpr hop⟩, congrArg op he⟩

/-- The Ore set obtained directly from the finite Følner property. -/
@[implicit_reducible]
def groupAlgebraOreSet_of_folner (hC : HasLeftFolnerSets C) :
    OreLocalization.OreSet (MonoidAlgebra ℚ C)⁰ :=
  groupAlgebraOreSet_of_small_products hC.hasSmallLeftProducts

end
end HZFormalization
