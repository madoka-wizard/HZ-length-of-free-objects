import WreathLength.MainResults

/-! # HZ-length of groups with an integral wreath quotient -/
namespace HZFormalization
open scoped Ordinal

/-- Compatibility name for the unrestricted lower bound. -/
theorem omega_opow_omega_le_hzLength_of_surjective_wreath {G : Type u} [Group G]
    (π : G →* IntegralWreath) (hπ : Function.Surjective π) :
    (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≤ hzLength G :=
  WreathLength.length_lower_bound π hπ

end HZFormalization
