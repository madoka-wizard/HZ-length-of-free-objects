import HZFormalization.OreTowerDatum
import HZFormalization.IteratedResidualLocality
import HZFormalization.LocalizationConstruction
import HZFormalization.ZetaDepth

/-! # The residual detection assertion in the concrete Ore tower -/

universe u

namespace HZFormalization

open scoped Ordinal

noncomputable section

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

/-- The action on the two detection coordinates is multiplication by the
same fraction unit in each coordinate. -/
def oreDetectionPairAction :
    C.carrier →* MulAut (Multiplicative (C.Fraction × C.Fraction)) :=
  let act := (DistribMulAction.toAddAut C.Fractionˣ (C.Fraction × C.Fraction)).comp C.fractionUnits
  { toFun := fun b => (act b).toMultiplicative
    map_one' := by rw [map_one]; rfl
    map_mul' := by intro b c; rw [map_mul]; rfl }

@[simp] theorem oreDetectionPairAction_apply (b : C.carrier) (x : C.Fraction × C.Fraction) :
    (oreDetectionPairAction C b (Multiplicative.ofAdd x)).toAdd = C.fractionUnits b • x :=
  rfl

/-- The target of the manuscript's assertion for the next residual. -/
abbrev OreDetectionPairGroup :=
    Multiplicative (C.Fraction × C.Fraction) ⋊[oreDetectionPairAction C] C.carrier

/-- The distinguished cyclic subgroup of the two-coordinate target. -/
def oreDetectionPairSigma (k : ℕ) : Multiplicative ℤ →*
    OreDetectionPairGroup (rationalOreTower k) :=
  SemidirectProduct.inr.comp (rationalOreTowerCyclicInclusion k)

variable {G E K : Type} [Group G] [Group E] [Group K]

/-- A detecting pair whose witnesses remain in the iterated residual of the source. -/
def PairDetectionAlong (η : G →* E) (ζ : G →* Multiplicative ℤ) (f : K →* E) (k : ℕ) : Prop :=
  ∃ ρ : E →* OreDetectionPairGroup (rationalOreTower k),
    IsZetaMap η ζ (oreDetectionPairSigma k) ρ ∧
    HasLowerCentralDepth ρ ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0}) * 2) ∧
    ∃ c d : K, c ∈ iteratedResidual K (k + 1) ∧ d ∈ iteratedResidual K (k + 1) ∧
      ρ (f c) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) ∧
      ρ (f d) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1))

end
end HZFormalization
