import HZFormalization.FreeToWreath.Base
import HZFormalization.InsertionResidualLift
import HZFormalization.InsertionSurfaceFamily
import HZFormalization.RationalOreTowerVectorLifting

/-! # Preserving the pair through the successor lift -/
namespace HZFormalization.FreeToWreath
open scoped Ordinal
noncomputable section
attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule successorIntersectionModule
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

/-- Lift the pair while retaining its witnesses in the source residual. -/
theorem lift_pair (k : ℕ) (h : PairDetection k) :
    ∃ ρ' : LW →* InsertionDetectionGroup (rationalOreTower k),
      IsZetaMap ηW SemidirectProduct.rightHom
        (SemidirectProduct.inr.comp (rationalOreTowerCyclicInclusion (k + 1))) ρ' ∧
      HasLowerCentralDepth ρ' ((ω : Ordinal.{0}) ^ (↑(k + 2) : Ordinal.{0})) ∧
      ∃ (c d : Q (k + 1)) (m n : InsertionModule (rationalOreTower k) ℚ),
        m 0 ≠ 0 ∧ ρ' (Lπ c) = ⟨Multiplicative.ofAdd m, 1⟩ ∧
        ρ' (Lπ d) = ⟨Multiplicative.ofAdd n, SemidirectProduct.inl (Multiplicative.ofAdd 1)⟩ := by
  exact exists_insertionLift_of_pairDetectionAlong k
    (rationalOreTower_vectorLiftProperty hW.hzMap SemidirectProduct.rightHom k)
    (fun n => (insertionTruncationIntersection_projective_countablyGenerated_rational
      (rationalOreTower k) ℚ (n + 1)).1)
    (fun n => (insertionTruncationIntersection_projective_countablyGenerated_rational
      (rationalOreTower k) ℚ (n + 1)).2) h

end
end HZFormalization.FreeToWreath
