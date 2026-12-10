import HZFormalization.GroupAlgebraFolnerOre
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Finite Følner sets in cyclic groups -/

namespace HZFormalization

open scoped Pointwise

noncomputable section

variable {G H : Type*} [Group G] [Group H] [DecidableEq G] [DecidableEq H]

/-- The finite Følner property is preserved by group isomorphism. -/
theorem HasLeftFolnerSets.of_mulEquiv (hG : HasLeftFolnerSets G) (e : G ≃* H) :
    HasLeftFolnerSets H := by
  intro T ε hε
  obtain ⟨S, hS, hs⟩ := hG (T.image e.symm) ε hε
  refine ⟨S.image e, hS.image _, fun g hg => ?_⟩
  have hg' : e.symm g ∈ T.image e.symm := Finset.mem_image.mpr ⟨g, hg, rfl⟩
  have hboundary : ((({e.symm g} : Finset G) * S) \ S).image e =
      (({g} : Finset H) * S.image e) \ S.image e := by
    rw [Finset.image_sdiff _ _ e.injective, Finset.image_mul e, Finset.image_singleton, e.apply_symm_apply]
  rw [← hboundary, Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective]
  exact hs _ hg'

/-- The whole group is a Følner set in a finite group. -/
theorem hasLeftFolnerSets_of_finite [Finite G] : HasLeftFolnerSets G := by
  letI := Fintype.ofFinite G
  intro T ε hε
  refine ⟨Finset.univ, ⟨1, Finset.mem_univ 1⟩, fun g _ => ?_⟩
  have h : (({g} : Finset G) * Finset.univ) \ Finset.univ = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
  rw [h, Finset.card_empty, Nat.cast_zero]
  apply mul_pos hε
  exact_mod_cast Finset.card_pos.mpr (⟨1, Finset.mem_univ 1⟩ : (Finset.univ : Finset G).Nonempty)

/-- Long intervals in the infinite cyclic group have uniformly small left boundaries. -/
theorem hasLeftFolnerSets_multiplicativeInt : HasLeftFolnerSets (Multiplicative ℤ) := by
  intro T ε hε
  let m := T.sup (fun g => g.toAdd.natAbs)
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (m : ℚ)) / ε)
  let e : ℤ ↪ Multiplicative ℤ := ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩
  let S := (Finset.Icc (0 : ℤ) (n : ℤ)).map e
  let U := (Finset.Icc (-(m : ℤ)) ((n : ℤ) + m)).map e
  have hS : S.Nonempty := ⟨e 0, Finset.mem_map.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
  have hSU : S ⊆ U := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
    exact Finset.mem_map.mpr ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hScard : S.card = n + 1 := by
    simp only [S, Finset.card_map, Int.card_Icc]
    omega
  have hUcard : U.card = n + 1 + 2 * m := by
    simp only [U, Finset.card_map, Int.card_Icc]
    omega
  have hsize : (2 : ℚ) * (m : ℚ) < ε * (S.card : ℚ) := by
    have hnS : (n : ℚ) < S.card := by rw [hScard]; exact_mod_cast Nat.lt_succ_self n
    calc
      _ < (n : ℚ) * ε := (div_lt_iff₀ hε).mp hn
      _ = ε * (n : ℚ) := mul_comm _ _
      _ < _ := mul_lt_mul_of_pos_left hnS hε
  refine ⟨S, hS, fun g hg => ?_⟩
  have hga : g.toAdd.natAbs ≤ m := Finset.le_sup (f := fun g : Multiplicative ℤ => g.toAdd.natAbs) hg
  have hgabs : |g.toAdd| ≤ (m : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hga
  have hmul : ({g} : Finset (Multiplicative ℤ)) * S ⊆ U := by
    intro a ha
    obtain ⟨g', hg', s, hs, rfl⟩ := Finset.mem_mul.mp ha
    have hgg : g' = g := Finset.mem_singleton.mp hg'
    subst g'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_Icc.mp hz
    obtain ⟨hg₁, hg₂⟩ := abs_le.mp hgabs
    exact Finset.mem_map.mpr ⟨g.toAdd + z, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hcard : ((({g} : Finset (Multiplicative ℤ)) * S) \ S).card ≤ 2 * m := by
    calc
      _ ≤ (U \ S).card := Finset.card_le_card fun x hx => by
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hmul hx₁, hx₂⟩
      _ = _ := by rw [Finset.card_sdiff_of_subset hSU, hUcard, hScard]; omega
  exact lt_of_le_of_lt (by exact_mod_cast hcard) hsize

/-- Every cyclic group has finite Følner sets. -/
theorem hasLeftFolnerSets_of_isCyclic [IsCyclic G] : HasLeftFolnerSets G := by
  rcases finite_or_infinite G with h | h
  · letI := h
    exact hasLeftFolnerSets_of_finite
  · letI := h
    exact hasLeftFolnerSets_multiplicativeInt.of_mulEquiv (intCyclicMulEquiv (G := G))

end
end HZFormalization
