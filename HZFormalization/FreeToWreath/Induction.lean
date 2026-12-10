import HZFormalization.InsertionOreResidualDetection
import HZFormalization.FreeToWreath.Successor

/-! # Induction on the detecting pair -/
namespace HZFormalization.FreeToWreath
open scoped Ordinal
noncomputable section
attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule
  successorIntersectionModule oreDetectionExteriorModule
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

/-- The coefficient cover needed at every level of the induction. -/
theorem coefficient_cover (k : ℕ) : Nonempty (OreDetectionCoefficients (rationalOreTower k)
    (rationalOreTowerCyclicInclusion k) ηW SemidirectProduct.rightHom
    k (rationalOreTowerDistinguished k)) := by
  cases k with
  | zero => exact base_coefficients
  | succ k =>
    apply insertion_oreDetectionCoefficients (rationalOreTower k) k
      (rationalOreTower_vectorLiftProperty hW.hzMap SemidirectProduct.rightHom k)
    intro V _ _ hV i
    letI := hV
    exact insertionTruncationIntersection_projective_countablyGenerated_rational (rationalOreTower k) V i

/-- Extract a pair from the four completed-relation witnesses. -/
theorem detect_pair (k : ℕ) (I : StepInput (rationalOreTower k)
    (rationalOreTowerCyclicInclusion k) k (rationalOreTowerDistinguished k)) : PairDetection k := by
  obtain ⟨D⟩ := coefficient_cover k
  exact D.detect hF.localTarget I

/-- Detecting pairs exist at every level. -/
theorem pair_detection (k : ℕ) : PairDetection k := by
  induction k with
  | zero => exact pair_base
  | succ k ih =>
    obtain ⟨ρ, hζ, hd, c, d, m, n, hm, hc, hd'⟩ := lift_pair k ih
    obtain ⟨I⟩ := nonempty_oreDetectionInput_of_insertion_lift (rationalOreTower k)
      (rationalOreTowerCyclicInclusion (k + 1)) ηW SemidirectProduct.rightHom Lπ hF.localTarget
      (k + 1) ρ hζ hd c d m n hm hc hd'
    exact detect_pair (k + 1) I

end
end HZFormalization.FreeToWreath
