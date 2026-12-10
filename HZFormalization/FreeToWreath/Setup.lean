import HZFormalization.OreDetectionInput
import HZFormalization.WreathOreResidualDetection
import HZFormalization.LocalizationConstruction
import HZFormalization.SurfaceFamily
import HZFormalization.LowerCentralUniverse

/-! # The free-to-wreath square (PDF, Sections 1 and 3)

The witnesses live in `LF`; the detecting homomorphisms have domain `LW`.
Keeping these two groups separate is essential for Theorem 1 of the PDF.
The original coefficient, completion, and lifting constructions are reused.
-/

namespace HZFormalization.FreeToWreath

open scoped Ordinal
noncomputable section
attribute [local instance] OreTowerStage.oreSet

abbrev F := SurfaceFreeGroup
abbrev LF := LocalizationGroup F
abbrev LW := LocalizationGroup IntegralWreath
abbrev ηF := localizationUnit F
abbrev ηW := localizationUnit IntegralWreath
abbrev hF := localizationUnit_isHZLocalization F
abbrev hW := localizationUnit_isHZLocalization IntegralWreath

/-- The PDF's x is the lamp generator and y is the shift generator. -/
abbrev epimorphism : F →* IntegralWreath := freeWreathMap 2
abbrev Lπ : LF →* LW := localizationMap epimorphism

@[simp] theorem epimorphism_x : epimorphism surfaceFreeX = wreathLamp := by
  simp [epimorphism, freeWreathMap, freeWreathGenerator, surfaceFreeX]

@[simp] theorem epimorphism_y : epimorphism surfaceFreeY = wreathShift := by
  simp [epimorphism, freeWreathMap, freeWreathGenerator, surfaceFreeY]

/-- Q_k in Lemma 1.1. -/
abbrev Q (k : ℕ) := iteratedResidual LF k

/-- Lemma 1.1: locality and the ordinal lower-central estimate. -/
theorem residual_local_and_bound (k : ℕ) :
    IsHZLocal (Q k) ∧ Q k ≤ lowerCentral LF (ω ^ (k : Ordinal.{0})) :=
  ⟨IsHZLocal.iteratedResidual hF.localTarget k, (iteratedResidual_bounds LF k).1⟩

/-- Naturality of the localization-to-completion comparison. -/
theorem toCompletion_square :
    hW.toCompletion.comp Lπ = (completionMap epimorphism).comp hF.toCompletion :=
  hF.toCompletion_natural epimorphism hW

/-- Proposition 1.2, with k indexed from zero: the pair belongs to Q_(k+1),
while rho factors through the stage of the localization of the wreath product. -/
abbrev PairDetection (k : ℕ) := PairDetectionAlong ηW SemidirectProduct.rightHom Lπ k

/-- The source-controlled input for the standard free-to-wreath square. -/
abbrev StepInput (C : OreTowerStage.{0}) (aToC : Multiplicative ℤ →* C.carrier)
    (k : ℕ) (g : C.carrier)  := OreDetectionInputAlong C aToC ηW SemidirectProduct.rightHom Lπ k g

end
end HZFormalization.FreeToWreath
