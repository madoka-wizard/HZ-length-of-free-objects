import HZFormalization.OreTowerDatum
import HZFormalization.IteratedResidual
import HZFormalization.ZetaDepth
import HZFormalization.SurfaceFamily

/-! # The input to the residual detection step -/

namespace HZFormalization

open scoped Ordinal

noncomputable section

attribute [local instance] OreTowerStage.oreSet

variable {A G E : Type} [Group A] [Group G] [Group E]

/-- The witnesses assumed in Proposition 6.20. The one-coordinate target
is the same semidirect product as the next group of the Ore tower. -/
structure OreDetectionInputAlong (C : OreTowerStage.{0}) (aToC : A →* C.carrier)
    (η : G →* E) (ζ : G →* A) {K : Type} [Group K] (f : K →* E) (k : ℕ) (g : C.carrier) where
  χ : E →* C.successor.carrier
  isZeta : IsZetaMap η ζ (C.successorInclusion.comp aToC) χ
  depth : HasLowerCentralDepth χ ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0}))
  p : K
  r : K
  s : K
  h : K
  hmem : h ∈ iteratedResidual K k
  p_image : χ (f p) = SemidirectProduct.inl (Multiplicative.ofAdd (1 : C.Fraction))
  r_image : χ (f r) = SemidirectProduct.inl (Multiplicative.ofAdd (C.fractionUnits g : C.Fraction))
  s_image : χ (f s) = 1
  h_image : (χ (f h)).right = g
  defect : inverseFirstCommutator r p * inverseFirstCommutator s h ∈ iteratedResidual K (k + 1)

/-- The shift used to detect the next residual in the manuscript. -/
def rationalOreTowerDistinguished : (k : ℕ) → (rationalOreTower k).carrier
  | 0 => Multiplicative.ofAdd (1 : ℤ)
  | k + 1 => SemidirectProduct.inl (Multiplicative.ofAdd (1 : (rationalOreTower k).Fraction))

end
end HZFormalization
