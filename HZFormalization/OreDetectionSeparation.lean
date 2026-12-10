import HZFormalization.OreTowerVectorLifting
import HZFormalization.UncountableLinearSeparation

/-! # Two independent coefficient values after extension to Ore fractions -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

attribute [local instance] OreTowerStage.oreSet fractionScalarModule

variable (C : OreTowerStage.{0})

local notation "S" => OreTowerGroupAlgebra C
local notation "D" => C.Fraction

variable {M : Type} [AddCommGroup M] [Module (OreTowerGroupAlgebra C) M]

/-- The natural map into the Ore scalar extension, linear over the original algebra. -/
def oreModuleLocalizationUnit : M →ₗ[S] OreLocalization S⁰ M where
  toFun m := m /ₒ (1 : S⁰)
  map_add' _ _ := add_oreDiv.symm
  map_smul' a m := by
    change (a • m) /ₒ (1 : S⁰) = (a /ₒ (1 : S⁰)) • (m /ₒ (1 : S⁰))
    rw [oreDiv_smul_char a m 1 1 a 1 (by simp)]
    simp

variable {W : Type} [AddCommGroup W] [Module (OreTowerGroupAlgebra C) W]

/-- Step 4 of Proposition 6.20 on the coefficient spaces. -/
theorem exists_oreLinearPair_of_uncountable [Countable W] (j : W →ₗ[S] M)
    (hinj : Function.Injective (oreModuleLocalizationUnit C (M := M))) (T : Set M) (hT : ¬ T.Countable) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ ℓ : M →ₗ[S] D × D,
      (∀ w, ℓ (j w) = 0) ∧ ℓ x = (1, 0) ∧ ℓ y = (0, 1) := by
  letI := C.fraction_countable
  let i := oreModuleLocalizationUnit C (M := M)
  let P := Submodule.span D (Set.range (i.comp j))
  have hP : (P : Set (OreLocalization S⁰ M)).Countable :=
    countable_submodule_span _ (Set.countable_range _)
  letI : Countable P := hP.to_subtype
  have hTi : ¬ (i '' T).Countable :=
    fun h => hT ((h.preimage hinj).mono (Set.subset_preimage_image _ _))
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, L, hL, hLx, hLy⟩ :=
    exists_linear_pair_of_uncountable (i '' T) hTi P
  let ℓ : OreLocalization S⁰ M →ₗ[S] D × D :=
    { toFun := L
      map_add' := L.map_add
      map_smul' a z := L.map_smul (oreFractionNumerator S a) z }
  exact ⟨x, hx, y, hy, ℓ.comp i, fun w => hL _ (Submodule.subset_span ⟨w, rfl⟩), hLx, hLy⟩

end
end HZFormalization
