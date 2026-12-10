import HZFormalization.FreeToWreath.Theorem

/-! # Public statements -/
namespace WreathLength
open HZFormalization
open scoped Ordinal

/-- The lower bound for an arbitrary group with an integral wreath quotient. -/
theorem length_lower_bound {G : Type u} [Group G]
    (π : G →* IntegralWreath) (hπ : Function.Surjective π) :
    (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≤ hzLength G :=
  FreeToWreath.length_lower_bound π hπ

/-- Every positive stage below omega to the omega has nontrivial image. -/
theorem free_to_wreath_image_nontrivial (α : Ordinal.{0}) (hα : 1 ≤ α)
    (hαω : α < (ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) :
    (lowerCentral FreeToWreath.LF α).map FreeToWreath.Lπ ≠ ⊥ :=
  FreeToWreath.lowerCentral_image_ne_bot α hα hαω

/-- The detecting pair on the indicated quotient stage, with source witnesses. -/
theorem detecting_pairs (k : ℕ) :
    let α := (ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0}) * 2
    ∃ ρ : LowerCentralQuotient FreeToWreath.LW α →*
        OreDetectionPairGroup (rationalOreTower k),
      ∃ p h : FreeToWreath.LF,
        p ∈ FreeToWreath.Q (k + 1) ∧ h ∈ FreeToWreath.Q (k + 1) ∧
        ρ (QuotientGroup.mk (FreeToWreath.Lπ p)) =
          SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) ∧
        ρ (QuotientGroup.mk (FreeToWreath.Lπ h)) =
          SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) :=
  FreeToWreath.pair_detection_on_stage k

end WreathLength
