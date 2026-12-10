import Mathlib.Algebra.Field.Opposite
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Opposite
import Mathlib.RingTheory.OreLocalization.Ring

/-! # Extending an anti-involution to Ore fractions -/

namespace HZFormalization

open scoped nonZeroDivisors
open MulOpposite

noncomputable section

/-- The division ring of left Ore fractions of a domain. -/
abbrev OreFractionDivisionRing (R : Type*) [Ring R] [OreLocalization.OreSet R⁰] :=
  OreLocalization R⁰ R

variable {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R] [OreLocalization.OreSet R⁰]

/-- The numerator embedding into the division ring of Ore fractions. -/
abbrev oreFractionNumerator (R : Type*) [Ring R] [OreLocalization.OreSet R⁰] :
    R →+* OreFractionDivisionRing R :=
  OreLocalization.numeratorRingHom

omit [Nontrivial R] [NoZeroDivisors R] in
theorem oreFractionNumerator_injective : Function.Injective (oreFractionNumerator R) :=
  OreLocalization.numeratorHom_inj (fun _ h => h.1)

private def oreDenominatorUnits {A : Type*} [DivisionRing A]
    (f : R →+* A) (hf : Function.Injective f) : R⁰ →* Aˣ where
  toFun s := Units.mk0 (f s) (fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp s.property) (hf (h.trans (map_zero f).symm)))
  map_one' := by
    apply Units.ext
    exact map_one f
  map_mul' s t := by
    apply Units.ext
    exact map_mul f (s : R) (t : R)

/-- An injective ring homomorphism into a division ring extends to the Ore fractions. -/
def oreFractionLift {A : Type*} [DivisionRing A]
    (f : R →+* A) (hf : Function.Injective f) : OreFractionDivisionRing R →+* A :=
  OreLocalization.universalHom f (oreDenominatorUnits f hf) (fun _ => rfl)

@[simp] theorem oreFractionLift_numerator {A : Type*} [DivisionRing A]
    (f : R →+* A) (hf : Function.Injective f) (r : R) :
    oreFractionLift f hf (oreFractionNumerator R r) = f r :=
  OreLocalization.universalHom_commutes _ _ _

/-- Ring homomorphisms out of the Ore fractions agree if they agree on numerators. -/
theorem oreFraction_ringHom_ext {A : Type*} [Semiring A]
    {f g : OreFractionDivisionRing R →+* A}
    (h : ∀ r, f (oreFractionNumerator R r) = g (oreFractionNumerator R r)) : f = g := by
  let n := g.comp (oreFractionNumerator R)
  let u := (Units.map g.toMonoidHom).comp
    (oreDenominatorUnits (oreFractionNumerator R) oreFractionNumerator_injective)
  have hu (s : R⁰) : n s = u s := rfl
  exact (OreLocalization.universalHom_unique n u hu f h).trans
    (OreLocalization.universalHom_unique n u hu g (fun _ => rfl)).symm

/-- The anti-homomorphism of the Ore fraction division ring induced by an injective
anti-homomorphism on the original domain. -/
def oreFractionAntiHom (a : R →+* Rᵐᵒᵖ) (ha : Function.Injective a) :
    OreFractionDivisionRing R →+* (OreFractionDivisionRing R)ᵐᵒᵖ :=
  oreFractionLift ((RingHom.op (oreFractionNumerator R)).comp a) (by
    intro x y h
    exact ha (unop_injective (oreFractionNumerator_injective (congrArg unop h))))

@[simp] theorem oreFractionAntiHom_numerator (a : R →+* Rᵐᵒᵖ) (ha : Function.Injective a) (r : R) :
    unop (oreFractionAntiHom a ha (oreFractionNumerator R r)) =
      oreFractionNumerator R (unop (a r)) := by
  rw [oreFractionAntiHom, oreFractionLift_numerator]
  rfl

theorem oreFractionAntiHom_mul (a : R →+* Rᵐᵒᵖ) (ha : Function.Injective a)
    (x y : OreFractionDivisionRing R) :
    unop (oreFractionAntiHom a ha (x * y)) =
      unop (oreFractionAntiHom a ha y) * unop (oreFractionAntiHom a ha x) := by
  rw [map_mul, unop_mul]

/-- The extension is involutive whenever the anti-homomorphism on the domain is involutive. -/
theorem oreFractionAntiHom_involutive (a : R →+* Rᵐᵒᵖ) (ha : Function.Injective a)
    (ha₂ : Function.Involutive fun x => unop (a x)) :
    Function.Involutive fun x => unop (oreFractionAntiHom a ha x) := by
  let D := OreFractionDivisionRing R
  let b := oreFractionAntiHom a ha
  let sq : D →+* D := (RingEquiv.opOp D).symm.toRingHom.comp ((RingHom.op b).comp b)
  have hsq : sq = RingHom.id D := by
    apply oreFraction_ringHom_ext
    intro r
    change unop (b (unop (b (oreFractionNumerator R r)))) = oreFractionNumerator R r
    rw [show b = oreFractionAntiHom a ha from rfl,
      oreFractionAntiHom_numerator, oreFractionAntiHom_numerator]
    exact congrArg (oreFractionNumerator R) (ha₂ r)
  exact DFunLike.congr_fun hsq

/-- The underlying rational-linear map of the anti-homomorphism. -/
def oreFractionAntiLinearMap [Module ℚ (OreFractionDivisionRing R)]
    (a : R →+* Rᵐᵒᵖ) (ha : Function.Injective a) :
    OreFractionDivisionRing R →ₗ[ℚ] OreFractionDivisionRing R :=
  ((opAddEquiv : OreFractionDivisionRing R ≃+ (OreFractionDivisionRing R)ᵐᵒᵖ).symm.toAddMonoidHom.comp
    (oreFractionAntiHom a ha).toAddMonoidHom).toRatLinearMap

@[simp] theorem oreFractionAntiLinearMap_apply [Module ℚ (OreFractionDivisionRing R)] (a : R →+* Rᵐᵒᵖ)
    (ha : Function.Injective a) (x : OreFractionDivisionRing R) :
    oreFractionAntiLinearMap a ha x = unop (oreFractionAntiHom a ha x) := rfl

end
end HZFormalization
