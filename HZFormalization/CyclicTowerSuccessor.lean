import HZFormalization.CyclicOreLaurentOrder
import HZFormalization.DivisionSuccessor
import HZFormalization.FolnerSolvable
import HZFormalization.RationalOreTower

/-! # The first successor in the rational group-algebra fraction tower -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

variable [OreLocalization.OreSet CyclicRationalGroupRing⁰]

/-- The first successor of the infinite cyclic group in Lemma 6.6. -/
abbrev CyclicOreSuccessor :=
  DivisionSuccessor (groupAlgebraOreUnit (Multiplicative ℤ))

local instance : LinearOrder CyclicOreField := cyclicOreLaurentOrder

local instance : IsStrictOrderedRing CyclicOreField := cyclicOreLaurentIsStrictOrderedRing

/-- The biorder extending the usual order of the infinite cyclic quotient. -/
@[implicit_reducible]
def cyclicOreSuccessorOrder : LinearOrder CyclicOreSuccessor :=
  divisionSuccessorOrder _

local instance : LinearOrder CyclicOreSuccessor := cyclicOreSuccessorOrder

theorem cyclicOreSuccessor_mulLeftStrictMono : MulLeftStrictMono CyclicOreSuccessor :=
  divisionSuccessor_mulLeftStrictMono _ cyclicOre_unit_pos

theorem cyclicOreSuccessor_mulRightStrictMono : MulRightStrictMono CyclicOreSuccessor :=
  divisionSuccessor_mulRightStrictMono _

theorem cyclicOreSuccessor_countable : Countable CyclicOreSuccessor := by
  letI : Countable CyclicOreField := countable_cyclicOreField
  letI : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  exact divisionSuccessor_countable _

theorem cyclicOreSuccessor_isSolvable : IsSolvable CyclicOreSuccessor :=
  divisionSuccessor_isSolvable _

theorem cyclicOreSuccessor_isMulTorsionFree : IsMulTorsionFree CyclicOreSuccessor :=
  divisionSuccessor_isMulTorsionFree _ cyclicOre_unit_pos

local instance : MulLeftStrictMono CyclicOreSuccessor := cyclicOreSuccessor_mulLeftStrictMono

local instance : IsSolvable CyclicOreSuccessor := cyclicOreSuccessor_isSolvable

/-- The left Ore condition on the rational group ring of the first successor. -/
@[implicit_reducible]
def cyclicOreSuccessorOreSet : OreLocalization.OreSet (MonoidAlgebra ℚ CyclicOreSuccessor)⁰ :=
  groupAlgebraOreSet_of_ordered_solvable _

/-- The right Ore condition on the rational group ring of the first successor. -/
@[implicit_reducible]
def cyclicOreSuccessorOppositeOreSet :
    OreLocalization.OreSet ((MonoidAlgebra ℚ CyclicOreSuccessor)ᵐᵒᵖ)⁰ :=
  groupAlgebraOppositeOreSet_of_ordered_solvable _

end

section TowerBase

open scoped RatFunc

@[implicit_reducible]
private noncomputable def towerBaseOreSet : OreLocalization.OreSet CyclicRationalGroupRing⁰ :=
  OreTowerStage.cyclicBase.oreSet

attribute [local instance] towerBaseOreSet

/-- The fraction division ring at level zero is the rational function field. -/
noncomputable def rationalOreTowerBaseEquivRatFunc : RationalOreTowerFraction 0 ≃ₐ[ℚ] RatFunc ℚ :=
  cyclicOreEquivRatFunc

/-- The canonical group map at level zero sends the integer exponent to the same power
of the rational function variable. -/
theorem rationalOreTowerBaseEquivRatFunc_unit (n : Multiplicative ℤ) :
    Units.map rationalOreTowerBaseEquivRatFunc.toRingEquiv.toMonoidHom
      ((rationalOreTower 0).fractionUnits n) = rationalFunctionVariable ^ n.toAdd :=
  cyclicOreEquivRatFunc_unit n

/-- The first recursive successor uses the additive group of the cyclic fraction field. -/
theorem rationalOreTowerGroup_one : RationalOreTowerGroup 1 = CyclicOreSuccessor := rfl

end TowerBase
end HZFormalization