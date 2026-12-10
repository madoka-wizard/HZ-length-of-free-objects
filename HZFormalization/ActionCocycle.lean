import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel

/-! # Normalized two-cocycles with an action and their twisted extensions -/

namespace HZFormalization

variable {G A M N : Type*} [Group G] [Group A] [AddCommGroup M] [AddCommGroup N]

/-- A normalized two-cocycle for a specified left action on an abelian group. -/
structure ActionCocycle (ρ : G →* AddAut M) where
  value : G → G → M
  one_left : ∀ g, value 1 g = 0
  one_right : ∀ g, value g 1 = 0
  cocycle : ∀ g h k, ρ g (value h k) + value g (h * k) = value g h + value (g * h) k

namespace ActionCocycle

variable {ρ : G →* AddAut M} {τ : G →* AddAut N}

/-- Apply an equivariant additive map to a normalized cocycle. -/
def map (c : ActionCocycle ρ) (f : M →+ N) (hf : ∀ g m, f (ρ g m) = τ g (f m)) : ActionCocycle τ where
  value g h := f (c.value g h)
  one_left g := by rw [c.one_left, map_zero]
  one_right g := by rw [c.one_right, map_zero]
  cocycle g h k := by
    simpa only [map_add, hf] using congrArg f (c.cocycle g h k)

end ActionCocycle

/-- The twisted product defined by a normalized two-cocycle. -/
@[ext]
structure TwistedExtension {ρ : G →* AddAut M} (c : ActionCocycle ρ) where
  coefficient : M
  base : G

namespace TwistedExtension

variable {ρ : G →* AddAut M} {τ : G →* AddAut N} {c : ActionCocycle ρ} {d : ActionCocycle τ}

instance : Group (TwistedExtension c) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.coefficient + ρ x.base y.coefficient + c.value x.base y.base, x.base * y.base⟩
  inv x := ⟨-ρ x.base⁻¹ x.coefficient - c.value x.base⁻¹ x.base, x.base⁻¹⟩
  mul_assoc x y z := by
    apply TwistedExtension.ext
    · change x.coefficient + ρ x.base y.coefficient + c.value x.base y.base +
          ρ (x.base * y.base) z.coefficient + c.value (x.base * y.base) z.base =
        x.coefficient + ρ x.base (y.coefficient + ρ y.base z.coefficient + c.value y.base z.base) +
          c.value x.base (y.base * z.base)
      rw [map_mul, AddAut.mul_apply, map_add, map_add]
      calc
        _ = x.coefficient + ρ x.base y.coefficient + ρ x.base (ρ y.base z.coefficient) +
          (c.value x.base y.base + c.value (x.base * y.base) z.base) := by abel
        _ = _ := by rw [← c.cocycle]; abel
    · exact mul_assoc _ _ _
  one_mul x := by
    apply TwistedExtension.ext
    · change 0 + ρ 1 x.coefficient + c.value 1 x.base = x.coefficient
      rw [map_one, AddAut.one_apply, c.one_left, zero_add, add_zero]
    · exact one_mul _
  mul_one x := by
    apply TwistedExtension.ext
    · change x.coefficient + ρ x.base 0 + c.value x.base 1 = x.coefficient
      rw [map_zero, c.one_right, add_zero, add_zero]
    · exact mul_one _
  inv_mul_cancel x := by
    apply TwistedExtension.ext
    · change -ρ x.base⁻¹ x.coefficient - c.value x.base⁻¹ x.base +
          ρ x.base⁻¹ x.coefficient + c.value x.base⁻¹ x.base = 0
      abel
    · exact inv_mul_cancel _

@[simp] theorem one_base : (1 : TwistedExtension c).base = 1 := rfl
@[simp] theorem one_coefficient : (1 : TwistedExtension c).coefficient = 0 := rfl
@[simp] theorem mul_base (x y : TwistedExtension c) : (x * y).base = x.base * y.base := rfl
@[simp] theorem mul_coefficient (x y : TwistedExtension c) :
    (x * y).coefficient = x.coefficient + ρ x.base y.coefficient + c.value x.base y.base := rfl

/-- The projection to the base group. -/
def projection (c : ActionCocycle ρ) : TwistedExtension c →* G where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem projection_apply (x : TwistedExtension c) : projection c x = x.base := rfl

theorem projection_surjective : Function.Surjective (projection c) := fun g => ⟨⟨0, g⟩, rfl⟩

/-- The canonical inclusion of the additive kernel. -/
def kernelEmbedding (c : ActionCocycle ρ) : Multiplicative M →* TwistedExtension c where
  toFun x := ⟨x.toAdd, 1⟩
  map_one' := rfl
  map_mul' x y := by
    apply TwistedExtension.ext
    · change x.toAdd + y.toAdd = x.toAdd + ρ 1 y.toAdd + c.value 1 1
      rw [map_one, AddAut.one_apply, c.one_left, add_zero]
    · exact (one_mul (1 : G)).symm

theorem kernelEmbedding_injective : Function.Injective (kernelEmbedding c) :=
  fun _ _ h => Multiplicative.toAdd.injective (congrArg coefficient h)

theorem kernelEmbedding_range : (kernelEmbedding c).range = (projection c).ker := by
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    rfl
  · intro h
    have hb : x.base = 1 := h
    exact ⟨Multiplicative.ofAdd x.coefficient, TwistedExtension.ext rfl hb.symm⟩

/-- An equivariant coefficient map compatible with the two cocycles induces a map over the base. -/
def mapCoefficients (f : M →+ N) (hf : ∀ g m, f (ρ g m) = τ g (f m))
    (hc : ∀ g h, f (c.value g h) = d.value g h) : TwistedExtension c →* TwistedExtension d where
  toFun x := ⟨f x.coefficient, x.base⟩
  map_one' := TwistedExtension.ext (map_zero f) rfl
  map_mul' x y := by
    apply TwistedExtension.ext
    · change f (x.coefficient + ρ x.base y.coefficient + c.value x.base y.base) =
        f x.coefficient + τ x.base (f y.coefficient) + d.value x.base y.base
      rw [map_add, map_add, hf, hc]
    · rfl

@[simp] theorem mapCoefficients_apply (f : M →+ N) (hf hc) (x : TwistedExtension c) :
    mapCoefficients (d := d) f hf hc x = ⟨f x.coefficient, x.base⟩ := rfl

theorem mapCoefficients_surjective (f : M →+ N) (hf hc) (hs : Function.Surjective f) :
    Function.Surjective (mapCoefficients (c := c) (d := d) f hf hc) := by
  intro x
  obtain ⟨m, hm⟩ := hs x.coefficient
  exact ⟨⟨m, x.base⟩, TwistedExtension.ext hm rfl⟩

/-- If the action on the coefficient kernel is trivial, the induced extension is central. -/
theorem mapCoefficients_ker_le_center (f : M →+ N) (hf hc)
    (hfix : ∀ g m, f m = 0 → ρ g m = m) :
    (mapCoefficients (c := c) (d := d) f hf hc).ker ≤ Subgroup.center (TwistedExtension c) := by
  intro x hx
  have heq : mapCoefficients (c := c) (d := d) f hf hc x = 1 := hx
  have hm : f x.coefficient = 0 := congrArg coefficient heq
  have hg : x.base = 1 := congrArg base heq
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply TwistedExtension.ext
  · rw [mul_coefficient, mul_coefficient, hg, map_one, AddAut.one_apply, c.one_left, c.one_right,
      hfix _ _ hm, add_zero, add_zero, add_comm]
  · rw [mul_base, mul_base, hg, mul_one, one_mul]

/-- A homomorphism on whose image the cocycle vanishes has a zero-coefficient section. -/
def sectionHom (σ : A →* G) (hc : ∀ a b, c.value (σ a) (σ b) = 0) : A →* TwistedExtension c where
  toFun a := ⟨0, σ a⟩
  map_one' := TwistedExtension.ext rfl (map_one σ)
  map_mul' a b := by
    apply TwistedExtension.ext
    · change 0 = 0 + ρ (σ a) 0 + c.value (σ a) (σ b)
      rw [map_zero, hc, add_zero, add_zero]
    · exact map_mul σ a b

@[simp] theorem sectionHom_apply (σ : A →* G) (hc) (a : A) :
    sectionHom (c := c) σ hc a = ⟨0, σ a⟩ := rfl

end TwistedExtension
end HZFormalization
