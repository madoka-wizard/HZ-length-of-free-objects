import HZFormalization.FreeToWreath.Theorem

/-! # Auxiliary statements linked from the local article -/
namespace WreathLength.Paper
open HZFormalization ExteriorSquareProduct
noncomputable section
attribute [local instance] OreTowerStage.oreSet oreDetectionExteriorModule

/-- The first limit stage of the free localization is its pronilpotent completion. -/
theorem free_completion_comparison : Function.Bijective FreeToWreath.hF.omegaStageToCompletion :=
  ⟨FreeToWreath.hF.omegaStageToCompletion_injective,
    FreeToWreath.hF.omegaStageToCompletion_surjective_of_abelianization
      (completionUnit_abelianization_surjective FreeToWreath.F)⟩

/-- Countable projective exterior coefficients and their invariant detector. -/
theorem exterior_coefficients (k : ℕ) :
    let C := rationalOreTower k
    let U := (⋀[ℚ]^2 C.Fraction)
    Module.Projective (OreTowerGroupAlgebra C) U ∧ Countable U ∧
      (∀ b : C.carrier, ∀ w : U,
        oreDetectionExteriorEvaluation C (MonoidAlgebra.of ℚ C.carrier b • w) =
          oreDetectionExteriorEvaluation C w) ∧
      oreDetectionExteriorEvaluation C
        (wedge ℚ (C.fractionUnits (rationalOreTowerDistinguished k) : C.Fraction) 1) ≠ 0 :=
  ⟨oreDetectionExterior_projective _, oreDetectionExterior_countable _,
    oreDetectionExteriorEvaluation_smul _,
    oreDetectionExteriorEvaluation_distinguished_ne_zero _ _ (rationalOreTowerDistinguished_ne_one k)⟩

end
end WreathLength.Paper
