import HZFormalization.GroupAlgebraFirstTerm
import HZFormalization.OreCoordinateMaps

/-! # Distinguished-coordinate first terms of the insertion fraction rings -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

variable (G I : Type*) [Group G] [IsSolvable G] [UniqueProds G]

attribute [local instance] groupPowerOreSet

/-- Separate the distinguished coordinate from all positive coordinates. -/
def groupPowerOptionSplit : (Option I → G) ≃* G × (I → G) where
  toFun x := (x none, fun i => x (some i))
  invFun x := fun i => i.elim x.1 x.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv x := rfl
  map_mul' _ _ := rfl

/-- A rational numerator as a polynomial in the distinguished group over the other fraction ring. -/
def distinguishedCoordinateNumerator : MonoidAlgebra ℚ (Option I → G) →+*
    MonoidAlgebra (GroupPowerFraction G I) G :=
  (MonoidAlgebra.mapRingHom G (oreFractionNumerator (MonoidAlgebra ℚ (I → G)))).comp
    (MonoidAlgebra.curryRingEquiv.toRingHom.comp
      (MonoidAlgebra.mapDomainRingEquiv ℚ (groupPowerOptionSplit G I)).toRingHom)

theorem distinguishedCoordinateNumerator_injective : Function.Injective (distinguishedCoordinateNumerator G I) := by
  have h : Function.Injective (MonoidAlgebra.mapRingHom G (oreFractionNumerator (MonoidAlgebra ℚ (I → G)))) := by
    intro a b hab
    apply MonoidAlgebra.ext
    intro g
    apply oreFractionNumerator_injective (R := MonoidAlgebra ℚ (I → G))
    simpa only [MonoidAlgebra.mapRingHom_apply] using
      congrArg (fun x : MonoidAlgebra (GroupPowerFraction G I) G => x g) hab
  exact h.comp (MonoidAlgebra.curryRingEquiv.injective.comp
    (MonoidAlgebra.mapDomainRingEquiv ℚ (groupPowerOptionSplit G I)).injective)

@[simp] theorem distinguishedCoordinateNumerator_single (g : Option I → G) (q : ℚ) :
    distinguishedCoordinateNumerator G I (MonoidAlgebra.single g q) =
      MonoidAlgebra.single (g none) (oreFractionNumerator _ (MonoidAlgebra.single (fun i => g (some i)) q)) := by
  simp only [distinguishedCoordinateNumerator, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, MonoidAlgebra.mapDomainRingEquiv_single, groupPowerOptionSplit,
    MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidAlgebra.curryRingEquiv_single,
    MonoidAlgebra.mapRingHom_single]

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

private def distinguishedNumeratorTerm : MonoidAlgebra ℚ (Option I → G) →*₀
    WithZero (G × (GroupPowerFraction G I)ˣ) :=
  groupAlgebraFirstTerm.comp (distinguishedCoordinateNumerator G I).toMonoidWithZeroHom

private theorem distinguishedNumeratorTerm_ne_zero (s : (MonoidAlgebra ℚ (Option I → G))⁰) :
    distinguishedNumeratorTerm G I s ≠ 0 := by
  apply groupAlgebraFirstTerm_ne_zero
  intro h
  exact (mem_nonZeroDivisors_iff_ne_zero.mp s.property) (distinguishedCoordinateNumerator_injective G I
    (h.trans (map_zero _).symm))

/-- The first distinguished exponent and nonzero coefficient of an insertion Ore fraction. -/
def distinguishedCoordinateTerm : GroupPowerFraction G (Option I) →*₀
    WithZero (G × (GroupPowerFraction G I)ˣ) :=
  oreFractionTermHom (distinguishedNumeratorTerm G I) (distinguishedNumeratorTerm_ne_zero G I)

theorem distinguishedCoordinateTerm_mul (x y : GroupPowerFraction G (Option I)) :
    distinguishedCoordinateTerm G I (x * y) = distinguishedCoordinateTerm G I x * distinguishedCoordinateTerm G I y :=
  map_mul _ x y

theorem distinguishedCoordinateTerm_ne_zero {x : GroupPowerFraction G (Option I)} (hx : x ≠ 0) :
    distinguishedCoordinateTerm G I x ≠ 0 := (map_ne_zero (distinguishedCoordinateTerm G I)).mpr hx

end
end HZFormalization
