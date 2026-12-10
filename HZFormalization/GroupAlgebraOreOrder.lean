import HZFormalization.GroupAlgebraLeadingCone
import HZFormalization.GroupAlgebraOreInversion
import HZFormalization.OreFractionOrder
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable

/-! # The leading coefficient order on rational group-algebra Ore fractions -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

variable (G : Type*) [Group G]

/-- The fraction division ring of a countable rational group algebra is countable. -/
theorem countable_groupAlgebraOreDivisionRing [Countable G] [OreSet (MonoidAlgebra ℚ G)⁰] :
    Countable (GroupAlgebraOreDivisionRing G) := by
  letI : Countable (MonoidAlgebra ℚ G) := inferInstanceAs (Countable (G →₀ ℚ))
  let represent (p : MonoidAlgebra ℚ G × (MonoidAlgebra ℚ G)⁰) :
      GroupAlgebraOreDivisionRing G := p.1 /ₒ p.2
  apply Function.Surjective.countable (f := represent)
  refine OreLocalization.ind (fun r s => ⟨(r, s), rfl⟩)

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

/-- Positivity in the rational group algebra is the sign of its lowest coefficient. -/
@[implicit_reducible]
def groupAlgebraLeadingOrder : LinearOrder (MonoidAlgebra ℚ G) :=
  positiveConeOrder GroupAlgebraPositive GroupAlgebraPositive.not_zero
    (fun _ _ => GroupAlgebraPositive.add) (fun _ => GroupAlgebraPositive.not_neg)
    (fun _ => GroupAlgebraPositive.or_neg_of_ne_zero)

local instance : LinearOrder (MonoidAlgebra ℚ G) := groupAlgebraLeadingOrder G

theorem groupAlgebraLeadingOrder_isStrictOrderedRing : IsStrictOrderedRing (MonoidAlgebra ℚ G) := by
  exact positiveConeOrder_isStrictOrderedRing (R := MonoidAlgebra ℚ G) GroupAlgebraPositive
    GroupAlgebraPositive.not_zero (fun _ _ => GroupAlgebraPositive.add)
    (fun _ => GroupAlgebraPositive.not_neg) (fun _ => GroupAlgebraPositive.or_neg_of_ne_zero)
    GroupAlgebraPositive.one (fun _ _ => GroupAlgebraPositive.mul)

omit [MulLeftStrictMono G] [MulRightStrictMono G] in
theorem groupAlgebraLeadingOrder_pos_iff (x : MonoidAlgebra ℚ G) :
    0 < x ↔ GroupAlgebraPositive x := by
  change GroupAlgebraPositive (x - 0) ↔ GroupAlgebraPositive x
  rw [sub_zero]

local instance : IsStrictOrderedRing (MonoidAlgebra ℚ G) :=
  groupAlgebraLeadingOrder_isStrictOrderedRing G

variable [OreSet (MonoidAlgebra ℚ G)⁰]

/-- The fraction order obtained by extending the leading coefficient order. -/
@[implicit_reducible]
def groupAlgebraOreOrder : LinearOrder (GroupAlgebraOreDivisionRing G) := oreFractionOrder

local instance : LinearOrder (GroupAlgebraOreDivisionRing G) := groupAlgebraOreOrder G

theorem groupAlgebraOreOrder_isStrictOrderedRing : IsStrictOrderedRing (GroupAlgebraOreDivisionRing G) :=
  oreFractionOrder_isStrictOrderedRing

theorem groupAlgebraOre_oreDiv_pos_iff (r : MonoidAlgebra ℚ G) (s : (MonoidAlgebra ℚ G)⁰)
    (hs : GroupAlgebraPositive (s : MonoidAlgebra ℚ G)) :
    (0 : GroupAlgebraOreDivisionRing G) < r /ₒ s ↔ GroupAlgebraPositive r :=
  (oreFraction_oreDiv_pos_iff r s ((groupAlgebraLeadingOrder_pos_iff G _).mpr hs)).trans
    (groupAlgebraLeadingOrder_pos_iff G r)

theorem groupAlgebraOreUnit_pos (g : G) :
    0 < (groupAlgebraOreUnit G g : GroupAlgebraOreDivisionRing G) := by
  change 0 < oreFractionNumerator (MonoidAlgebra ℚ G) (MonoidAlgebra.of ℚ G g)
  rw [oreFraction_numerator_pos_iff, groupAlgebraLeadingOrder_pos_iff]
  exact GroupAlgebraPositive.single g zero_lt_one

end
end HZFormalization
