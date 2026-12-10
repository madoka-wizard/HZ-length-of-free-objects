import HZFormalization.OreDetectionStep
import HZFormalization.OreDetectionExterior

/-! # The coefficient data used by the detection argument -/
namespace HZFormalization
open ExteriorSquareProduct
open scoped Ordinal nonZeroDivisors
noncomputable section
attribute [local instance] OreTowerStage.oreSet oreDetectionExteriorModule
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

variable {A G E : Type} [Group A] [Group G] [Group E]

/-- A filtered coefficient cover, together with its lifting and separation properties. -/
structure OreDetectionCoefficients (C : OreTowerStage.{0}) (aToC : A →* C.carrier)
    (η : G →* E) (ζ : G →* A) (k : ℕ) (g : C.carrier) where
  M : Type
  [addGroup : AddCommGroup M]
  [rationalModule : Module ℚ M]
  [ringModule : Module (OreTowerGroupAlgebra C) M]
  j : (⋀[ℚ]^2 C.Fraction) →ₗ[OreTowerGroupAlgebra C] M
  filtration : ℕ → Submodule ℚ M
  zero : filtration 0 = ⊤
  step : ∀ n m, m ∈ filtration n →
    (MonoidAlgebra.of ℚ C.carrier g - 1) • m ∈ filtration (n + 1)
  inverse : ∀ m : M,
    (MonoidAlgebra.of ℚ C.carrier g⁻¹ - 1) • m ∈ filtration 1
  strict : ∀ (n : ℕ) (m : M), m ∉ filtration 1 →
    (MonoidAlgebra.of ℚ C.carrier g - 1) ^ n • m ∉ filtration (n + 1)
  distinguished : j (wedge ℚ (C.fractionUnits g : C.Fraction) 1) ∉ filtration 1
  injective : Function.Injective (oreModuleLocalizationUnit C (M := M))
  lift : OreTowerModuleLiftProperty C aToC η ζ j
    ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0}))

variable {C : OreTowerStage.{0}} {aToC : A →* C.carrier}
  {η : G →* E} {ζ : G →* A} {k : ℕ} {g : C.carrier}

/-- Extract a source-controlled pair from one coefficient cover. -/
theorem OreDetectionCoefficients.detect
    (D : OreDetectionCoefficients C aToC η ζ k g)
    {K : Type} [Group K] {f : K →* E} (hK : IsHZLocal K)
    (I : OreDetectionInputAlong C aToC η ζ f k g) :
    ∃ ρ : E →* OreDetectionPairGroup C,
      IsZetaMap η ζ (SemidirectProduct.inr.comp aToC) ρ ∧
      HasLowerCentralDepth ρ ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0}) * 2) ∧
      ∃ c d : K, c ∈ iteratedResidual K (k + 1) ∧ d ∈ iteratedResidual K (k + 1) ∧
        ρ (f c) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) ∧
        ρ (f d) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) := by
  letI := D.addGroup
  letI := D.rationalModule
  letI := D.ringModule
  letI := oreDetectionExterior_countable C
  exact oreDetectionStep_of_filteredLift_along C hK I (oreDetectionExterior_action C)
    D.j D.filtration D.zero D.step D.inverse D.strict D.distinguished D.injective D.lift

end
end HZFormalization
