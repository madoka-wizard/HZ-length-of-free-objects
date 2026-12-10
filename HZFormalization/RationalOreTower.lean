import HZFormalization.GroupAlgebraOreOrder
import HZFormalization.DivisionSuccessor
import HZFormalization.FolnerSolvable

/-! # The recursive rational Ore fraction tower -/

namespace HZFormalization

open scoped nonZeroDivisors

universe u

/-- A countable solvable group with a specified biorder. -/
structure OreTowerStage where
  carrier : Type u
  group : Group carrier
  order : LinearOrder carrier
  mulLeftStrictMono : @MulLeftStrictMono carrier group.toMulOneClass.toMul order.toLT
  mulRightStrictMono : @MulRightStrictMono carrier group.toMulOneClass.toMul order.toLT
  countable : Countable carrier
  solvable : @IsSolvable carrier group

attribute [instance] OreTowerStage.group OreTowerStage.order OreTowerStage.mulLeftStrictMono
  OreTowerStage.mulRightStrictMono OreTowerStage.countable OreTowerStage.solvable

namespace OreTowerStage

noncomputable section

variable (C : OreTowerStage)

/-- The left Ore condition on this stage's rational group algebra. -/
@[implicit_reducible]
def oreSet : OreLocalization.OreSet (MonoidAlgebra ℚ C.carrier)⁰ :=
  groupAlgebraOreSet_of_ordered_solvable _

attribute [local instance] oreSet

/-- The fraction division ring of a tower stage. -/
abbrev Fraction := GroupAlgebraOreDivisionRing C.carrier

theorem fraction_countable : Countable C.Fraction :=
  countable_groupAlgebraOreDivisionRing _

theorem torsionFree : IsMulTorsionFree C.carrier := inferInstance

/-- Arbitrary Cartesian powers have rational group algebras that are two-sided Ore domains. -/
theorem power_twoSidedOreDomain (I : Type*) :
    IsDomain (MonoidAlgebra ℚ (I → C.carrier)) ∧
    Nonempty (OreLocalization.OreSet (MonoidAlgebra ℚ (I → C.carrier))⁰) ∧
    Nonempty (OreLocalization.OreSet ((MonoidAlgebra ℚ (I → C.carrier))ᵐᵒᵖ)⁰) :=
  ⟨inferInstance, groupAlgebra_twoSidedOre_of_solvable_power I C.carrier⟩

/-- The canonical multiplicative action of a stage on its fraction division ring. -/
def fractionUnits : C.carrier →* C.Fractionˣ :=
  groupAlgebraOreUnit C.carrier

/-- The order on the fraction ring extending the least-coefficient order. -/
@[implicit_reducible]
def fractionOrder : LinearOrder C.Fraction := groupAlgebraOreOrder C.carrier

attribute [local instance] fractionOrder

theorem fractionOrder_isStrictOrderedRing : IsStrictOrderedRing C.Fraction :=
  groupAlgebraOreOrder_isStrictOrderedRing C.carrier

attribute [local instance] fractionOrder_isStrictOrderedRing

theorem fractionUnits_pos (g : C.carrier) : 0 < (C.fractionUnits g : C.Fraction) :=
  groupAlgebraOreUnit_pos C.carrier g

theorem fractionUnits_mul_strictMono (g : C.carrier) :
    StrictMono (fun x : C.Fraction => (C.fractionUnits g : C.Fraction) * x) :=
  fun _ _ h => mul_lt_mul_of_pos_left h (C.fractionUnits_pos g)

/-- The successor from (6.2), ordered by the quotient coordinate first. -/
def successor : OreTowerStage where
  carrier := DivisionSuccessor C.fractionUnits
  group := inferInstance
  order := divisionSuccessorOrder _
  mulLeftStrictMono := divisionSuccessor_mulLeftStrictMono _ C.fractionUnits_pos
  mulRightStrictMono := divisionSuccessor_mulRightStrictMono _
  countable := by
    letI := C.fraction_countable
    exact divisionSuccessor_countable _
  solvable := divisionSuccessor_isSolvable _

/-- Inclusion of one stage in its semidirect-product successor. -/
def successorInclusion : C.carrier →* C.successor.carrier :=
  SemidirectProduct.inr

theorem successorInclusion_injective : Function.Injective C.successorInclusion :=
  SemidirectProduct.inr_injective

/-- The cyclic stage of the tower, ordered by the order on the integer exponents. -/
def cyclicBase : OreTowerStage where
  carrier := Multiplicative ℤ
  group := inferInstance
  order := inferInstance
  mulLeftStrictMono := inferInstance
  mulRightStrictMono := inferInstance
  countable := Multiplicative.toAdd.injective.countable
  solvable := inferInstance

end
end OreTowerStage

/-- The tower starting at the infinite cyclic group in (6.2). -/
noncomputable def rationalOreTower : ℕ → OreTowerStage
  | 0 => OreTowerStage.cyclicBase
  | k + 1 => (rationalOreTower k).successor

/-- The group at level `k` of (6.2). -/
abbrev RationalOreTowerGroup (k : ℕ) := (rationalOreTower k).carrier

/-- The fraction division ring at level `k` of (6.2). -/
abbrev RationalOreTowerFraction (k : ℕ) := (rationalOreTower k).Fraction

end HZFormalization
