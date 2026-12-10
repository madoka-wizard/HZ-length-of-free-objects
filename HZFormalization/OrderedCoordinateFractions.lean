import HZFormalization.GroupAlgebraOreOrder
import HZFormalization.OreCoordinateMaps
import Mathlib.Order.PiLex

/-! # Order-preserving embeddings between coordinate Ore fractions -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

private theorem oreFractionNumerator_mul_oreDiv {R : Type*} [Ring R] [OreSet R⁰] (r : R) (s : R⁰) :
    oreFractionNumerator R (s : R) * (r /ₒ s) = oreFractionNumerator R r :=
  OreLocalization.mul_cancel

section GroupAlgebra

variable {G H : Type*} [Group G] [Group H] [LinearOrder G] [LinearOrder H]

/-- A strictly increasing reindexing preserves the sign of the lowest nonzero coefficient. -/
theorem GroupAlgebraPositive.mapDomain {f : G →* H} (hf : StrictMono f)
    {r : MonoidAlgebra ℚ G} (hr : GroupAlgebraPositive r) :
    GroupAlgebraPositive (MonoidAlgebra.mapDomainRingHom ℚ f r) := by
  obtain ⟨g, hg, hzero⟩ := hr
  change GroupAlgebraPositive (Finsupp.mapDomain f r)
  refine ⟨f g, ?_, ?_⟩
  · rwa [Finsupp.mapDomain_apply hf.injective]
  · intro h hh
    by_cases hmem : h ∈ Set.range f
    · obtain ⟨g', rfl⟩ := hmem
      rw [Finsupp.mapDomain_apply hf.injective]
      exact hzero g' (hf.lt_iff_lt.mp hh)
    · exact Finsupp.mapDomain_notin_range r h hmem

variable [MulLeftStrictMono G] [MulRightStrictMono G]
  [MulLeftStrictMono H] [MulRightStrictMono H]
  [OreSet (MonoidAlgebra ℚ G)⁰] [OreSet (MonoidAlgebra ℚ H)⁰]

local instance : LinearOrder (MonoidAlgebra ℚ G) := groupAlgebraLeadingOrder G
local instance : LinearOrder (MonoidAlgebra ℚ H) := groupAlgebraLeadingOrder H
local instance : IsStrictOrderedRing (MonoidAlgebra ℚ G) := groupAlgebraLeadingOrder_isStrictOrderedRing G
local instance : IsStrictOrderedRing (MonoidAlgebra ℚ H) := groupAlgebraLeadingOrder_isStrictOrderedRing H
local instance : LinearOrder (GroupAlgebraOreDivisionRing G) := groupAlgebraOreOrder G
local instance : LinearOrder (GroupAlgebraOreDivisionRing H) := groupAlgebraOreOrder H
local instance : IsStrictOrderedRing (GroupAlgebraOreDivisionRing G) := groupAlgebraOreOrder_isStrictOrderedRing G
local instance : IsStrictOrderedRing (GroupAlgebraOreDivisionRing H) := groupAlgebraOreOrder_isStrictOrderedRing H

omit [MulLeftStrictMono G] in
/-- Ore functoriality applied to a left-fraction representative. -/
theorem groupAlgebraOreMap_oreDiv (f : G →* H) (hf : Function.Injective f)
    (r : MonoidAlgebra ℚ G) (s : (MonoidAlgebra ℚ G)⁰) (t : (MonoidAlgebra ℚ H)⁰)
    (ht : (t : MonoidAlgebra ℚ H) = MonoidAlgebra.mapDomainRingHom ℚ f (s : MonoidAlgebra ℚ G)) :
    groupAlgebraOreMap f hf (r /ₒ s) = MonoidAlgebra.mapDomainRingHom ℚ f r /ₒ t := by
  have ht0 : oreFractionNumerator _ (t : MonoidAlgebra ℚ H) ≠ 0 := by
    intro h
    apply (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
    exact oreFractionNumerator_injective (h.trans (map_zero _).symm)
  apply mul_left_cancel₀ ht0
  calc
    _ = groupAlgebraOreMap f hf (oreFractionNumerator _ (s : MonoidAlgebra ℚ G) * (r /ₒ s)) := by
      rw [map_mul, groupAlgebraOreMap_numerator, ht]
    _ = oreFractionNumerator _ (MonoidAlgebra.mapDomainRingHom ℚ f r) :=
      (congrArg (groupAlgebraOreMap f hf) (oreFractionNumerator_mul_oreDiv r s)).trans
        (groupAlgebraOreMap_numerator f hf r)
    _ = _ := (oreFractionNumerator_mul_oreDiv _ t).symm

/-- The map of ordered Ore fields induced by a strictly increasing group map preserves positivity. -/
theorem groupAlgebraOreMap_pos {f : G →* H} (hf : StrictMono f)
    {x : GroupAlgebraOreDivisionRing G} (hx : 0 < x) : 0 < groupAlgebraOreMap f hf.injective x := by
  change OreFractionPositive (x - 0) at hx
  rw [sub_zero] at hx
  obtain ⟨r, s, hr, hs, rfl⟩ := hx
  have hr' := ((groupAlgebraLeadingOrder_pos_iff G r).mp hr).mapDomain hf
  have hs' := ((groupAlgebraLeadingOrder_pos_iff G (s : MonoidAlgebra ℚ G)).mp hs).mapDomain hf
  let t : (MonoidAlgebra ℚ H)⁰ := ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr
    (ne_of_gt ((groupAlgebraLeadingOrder_pos_iff H _).mpr hs'))⟩
  rw [groupAlgebraOreMap_oreDiv f hf.injective r s t rfl]
  exact (groupAlgebraOre_oreDiv_pos_iff H _ t hs').mpr hr'

theorem groupAlgebraOreMap_strictMono {f : G →* H} (hf : StrictMono f) :
    StrictMono (groupAlgebraOreMap f hf.injective) := by
  intro x y h
  have hpos := groupAlgebraOreMap_pos hf (sub_pos.mpr h)
  exact sub_pos.mp ((map_sub (groupAlgebraOreMap f hf.injective) y x) ▸ hpos)

end GroupAlgebra

section Coordinates

variable {G I J : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]
  [LinearOrder I] [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]

/-- The earliest differing coordinate has priority in the lexicographic order. -/
@[implicit_reducible]
def groupPowerLexOrder (I G : Type*) [LinearOrder I] [WellFoundedLT I] [LinearOrder G] :
    LinearOrder (I → G) :=
  LinearOrder.lift' (toLex : (I → G) ≃ Lex (I → G)) toLex.injective

local instance : LinearOrder (I → G) := groupPowerLexOrder I G
local instance : LinearOrder (J → G) := groupPowerLexOrder J G
local instance (priority := 2000) : LT (I → G) := (groupPowerLexOrder I G).toLT
local instance (priority := 2000) : LT (J → G) := (groupPowerLexOrder J G).toLT

omit [MulRightStrictMono G] in
theorem groupPowerLex_mulLeftStrictMono : MulLeftStrictMono (I → G) := by
  constructor
  rintro z x y ⟨i, he, hi⟩
  exact ⟨i, fun j hj => congrArg (z j * ·) (he j hj), mul_lt_mul_right hi (z i)⟩

omit [MulLeftStrictMono G] in
theorem groupPowerLex_mulRightStrictMono : MulRightStrictMono (I → G) := by
  constructor
  rintro z x y ⟨i, he, hi⟩
  exact ⟨i, fun j hj => congrArg (· * z j) (he j hj), mul_lt_mul_left hi (z i)⟩

omit [MulLeftStrictMono G] [MulRightStrictMono G] in
theorem coordinateExtend_strictMono (f : I ↪ J) (hf : StrictMono f) :
    @StrictMono (I → G) (J → G) (groupPowerLexOrder I G).toPreorder (groupPowerLexOrder J G).toPreorder
      (coordinateExtend (G := G) f) := by
  rintro x y ⟨i, he, hi⟩
  refine ⟨f i, ?_, ?_⟩
  · intro j hj
    change coordinateExtend f x j = coordinateExtend f y j
    by_cases hmem : j ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hmem
      simpa only [coordinateExtend_apply] using he k (hf.lt_iff_lt.mp hj)
    · rw [coordinateExtend_apply_of_not_mem f x hmem, coordinateExtend_apply_of_not_mem f y hmem]
  · change coordinateExtend f x (f i) < coordinateExtend f y (f i)
    simpa only [coordinateExtend_apply] using hi

variable [IsSolvable G] [UniqueProds G]

attribute [local instance] groupPowerOreSet

local instance : MulLeftStrictMono (I → G) := groupPowerLex_mulLeftStrictMono
local instance : MulRightStrictMono (I → G) := groupPowerLex_mulRightStrictMono
local instance : MulLeftStrictMono (J → G) := groupPowerLex_mulLeftStrictMono
local instance : MulRightStrictMono (J → G) := groupPowerLex_mulRightStrictMono

variable (G I) in
/-- The order on a coordinate fraction ring induced by the lexicographic group biorder. -/
@[implicit_reducible]
def groupPowerFractionOrder :
    LinearOrder (GroupPowerFraction G I) :=
  groupAlgebraOreOrder (I → G)

local instance : LinearOrder (GroupPowerFraction G I) := groupPowerFractionOrder G I
local instance : LinearOrder (GroupPowerFraction G J) := groupPowerFractionOrder G J

theorem groupPowerFractionOrder_isStrictOrderedRing : IsStrictOrderedRing (GroupPowerFraction G I) :=
  groupAlgebraOreOrder_isStrictOrderedRing (I → G)

/-- Increasing coordinate maps preserve the sign of any Ore fraction. -/
theorem groupPowerFractionMap_strictMono (f : I ↪ J) (hf : StrictMono f) :
    StrictMono (groupPowerFractionMap G f) :=
  groupAlgebraOreMap_strictMono (coordinateExtend_strictMono f hf)

end Coordinates

end
end HZFormalization
