import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

/-! # Central extensions from normalized additive cocycles -/

universe u v

namespace HZFormalization

/-- A normalized two-cocycle with trivial action on the coefficients. -/
structure CentralCocycle (G : Type u) (A : Type v) [Group G] [AddCommGroup A] where
  value : G → G → A
  one_left : ∀ g, value 1 g = 0
  one_right : ∀ g, value g 1 = 0
  cocycle : ∀ g h k, value g h + value (g * h) k = value h k + value g (h * k)

variable {G : Type u} {A : Type v} [Group G] [AddCommGroup A]

/-- The group obtained by adjoining a central coordinate using a two-cocycle. -/
@[ext]
structure CocycleExtension (c : CentralCocycle G A) where
  central : A
  base : G

namespace CocycleExtension

variable {c : CentralCocycle G A}

instance : Group (CocycleExtension c) where
  mul x y := ⟨x.central + y.central + c.value x.base y.base, x.base * y.base⟩
  one := ⟨0, 1⟩
  inv x := ⟨-x.central - c.value x.base⁻¹ x.base, x.base⁻¹⟩
  mul_assoc x y z := by
    apply CocycleExtension.ext
    · change x.central + y.central + c.value x.base y.base + z.central +
          c.value (x.base * y.base) z.base =
        x.central + (y.central + z.central + c.value y.base z.base) +
          c.value x.base (y.base * z.base)
      calc
        _ = x.central + y.central + z.central +
              (c.value x.base y.base + c.value (x.base * y.base) z.base) := by abel
        _ = _ := by rw [c.cocycle]; abel
    · exact mul_assoc _ _ _
  one_mul x := by
    apply CocycleExtension.ext
    · change 0 + x.central + c.value 1 x.base = x.central
      simp [c.one_left]
    · exact one_mul _
  mul_one x := by
    apply CocycleExtension.ext
    · change x.central + 0 + c.value x.base 1 = x.central
      simp [c.one_right]
    · exact mul_one _
  inv_mul_cancel x := by
    apply CocycleExtension.ext
    · change -x.central - c.value x.base⁻¹ x.base + x.central + c.value x.base⁻¹ x.base = 0
      abel
    · exact inv_mul_cancel _

@[simp] theorem mul_central (x y : CocycleExtension c) :
    (x * y).central = x.central + y.central + c.value x.base y.base := rfl

/-- Projection onto the group on which the cocycle is defined. -/
def projection : CocycleExtension c →* G where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem projection_apply (x : CocycleExtension c) : projection x = x.base := rfl

end CocycleExtension

end HZFormalization
