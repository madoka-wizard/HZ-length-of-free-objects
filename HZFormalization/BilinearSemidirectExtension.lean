import HZFormalization.FreeBilinearCocycle
import HZFormalization.SurfaceFamily

/-! # Equivariant bilinear cocycle extensions -/

namespace HZFormalization

open scoped commutatorElement

variable {V M B : Type*} [AddCommGroup V] [AddCommGroup M] [Group B]

/-- The underlying additive action of a multiplicative automorphism on a tagged group. -/
abbrev actionAdd {U : Type*} [AddCommGroup U] (a : B →* MulAut (Multiplicative U))
    (b : B) (u : U) : U :=
  (a b (Multiplicative.ofAdd u)).toAdd

@[simp] theorem actionAdd_zero {U : Type*} [AddCommGroup U] (a : B →* MulAut (Multiplicative U)) (b : B) :
    actionAdd a b 0 = 0 := by
  exact congrArg Multiplicative.toAdd (map_one (a b))

@[simp] theorem actionAdd_add {U : Type*} [AddCommGroup U] (a : B →* MulAut (Multiplicative U))
    (b : B) (u v : U) : actionAdd a b (u + v) = actionAdd a b u + actionAdd a b v := by
  exact congrArg Multiplicative.toAdd (map_mul (a b) (Multiplicative.ofAdd u) (Multiplicative.ofAdd v))

@[simp] theorem actionAdd_one {U : Type*} [AddCommGroup U] (a : B →* MulAut (Multiplicative U)) (u : U) :
    actionAdd a 1 u = u := by
  simp only [actionAdd, map_one, MulAut.one_apply, toAdd_ofAdd]

@[simp] theorem actionAdd_mul {U : Type*} [AddCommGroup U] (a : B →* MulAut (Multiplicative U))
    (b d : B) (u : U) : actionAdd a (b * d) u = actionAdd a b (actionAdd a d u) := by
  simp only [actionAdd, map_mul, MulAut.mul_apply, ofAdd_toAdd]

variable (α : B →* MulAut (Multiplicative V)) (β : B →* MulAut (Multiplicative M))
variable (c : V →ₗ[ℤ] V →ₗ[ℤ] M)

/-- A bilinear cocycle is equivariant for the actions on its lamps and coefficients. -/
def BilinearCocycleEquivariant : Prop :=
  ∀ b x y, actionAdd β b (c x y) = c (actionAdd α b x) (actionAdd α b y)

variable (hc : BilinearCocycleEquivariant α β c)

/-- Equivariance induces an action on the bilinear central extension. -/
def bilinearCocycleAction : B →* MulAut (CocycleExtension (bilinearCocycle c)) where
  toFun b :=
    { toFun := fun x => ⟨actionAdd β b x.central, α b x.base⟩
      invFun := fun x => ⟨actionAdd β b⁻¹ x.central, α b⁻¹ x.base⟩
      left_inv := by
        intro x
        apply CocycleExtension.ext
        · change actionAdd β b⁻¹ (actionAdd β b x.central) = x.central
          rw [← actionAdd_mul, inv_mul_cancel, actionAdd_one]
        · change α b⁻¹ (α b x.base) = x.base
          rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      right_inv := by
        intro x
        apply CocycleExtension.ext
        · change actionAdd β b (actionAdd β b⁻¹ x.central) = x.central
          rw [← actionAdd_mul, mul_inv_cancel, actionAdd_one]
        · change α b (α b⁻¹ x.base) = x.base
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      map_mul' := by
        intro x y
        apply CocycleExtension.ext
        · change actionAdd β b (x.central + y.central + c x.base.toAdd y.base.toAdd) =
            actionAdd β b x.central + actionAdd β b y.central +
              c (actionAdd α b x.base.toAdd) (actionAdd α b y.base.toAdd)
          simp only [actionAdd_add, hc b]
        · exact map_mul (α b) _ _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply CocycleExtension.ext
    · exact actionAdd_one β x.central
    · change α 1 x.base = x.base
      rw [map_one, MulAut.one_apply]
  map_mul' b d := by
    apply MulEquiv.ext
    intro x
    apply CocycleExtension.ext
    · exact actionAdd_mul β b d x.central
    · change α (b * d) x.base = α b (α d x.base)
      rw [map_mul, MulAut.mul_apply]

/-- The semidirect group obtained from the equivariant bilinear cocycle. -/
abbrev BilinearSemidirectExtension :=
  CocycleExtension (bilinearCocycle c) ⋊[bilinearCocycleAction α β c hc] B

/-- Forgetting the cocycle coefficient gives the extension projection. -/
def bilinearSemidirectProjection :
    BilinearSemidirectExtension α β c hc →* Multiplicative V ⋊[α] B :=
  SemidirectProduct.map CocycleExtension.projection (MonoidHom.id B) (fun _ => rfl)

theorem bilinearSemidirectProjection_surjective :
    Function.Surjective (bilinearSemidirectProjection α β c hc) := by
  intro x
  exact ⟨⟨⟨0, x.left⟩, x.right⟩, rfl⟩

/-- Insert a cocycle coefficient in the kernel of the projection. -/
def bilinearSemidirectKernel : Multiplicative M →* BilinearSemidirectExtension α β c hc :=
  SemidirectProduct.inl.comp
    { toFun := fun m => ⟨m.toAdd, 1⟩
      map_one' := rfl
      map_mul' := by
        intro x y
        apply CocycleExtension.ext
        · change x.toAdd + y.toAdd = x.toAdd + y.toAdd + (bilinearCocycle c).value 1 1
          rw [(bilinearCocycle c).one_left, add_zero]
        · exact (mul_one 1).symm }

theorem bilinearSemidirectKernel_injective :
    Function.Injective (bilinearSemidirectKernel α β c hc) := by
  intro x y h
  exact Multiplicative.toAdd.injective (congrArg
    (fun g : BilinearSemidirectExtension α β c hc => g.left.central) h)

theorem bilinearSemidirectProjection_eq_one_iff (g : BilinearSemidirectExtension α β c hc) :
    bilinearSemidirectProjection α β c hc g = 1 ↔
      g = bilinearSemidirectKernel α β c hc (Multiplicative.ofAdd g.left.central) := by
  constructor
  · intro hg
    apply SemidirectProduct.ext
    · apply CocycleExtension.ext
      · rfl
      · exact congrArg (fun g : Multiplicative V ⋊[α] B => g.left) hg
    · exact congrArg (fun g : Multiplicative V ⋊[α] B => g.right) hg
  · intro hg
    conv_lhs => rw [hg]
    rfl

theorem bilinearSemidirect_mul_coefficient (x y : BilinearSemidirectExtension α β c hc) :
    (x * y).left.central = x.left.central + actionAdd β x.right y.left.central +
      c x.left.base.toAdd (actionAdd α x.right y.left.base.toAdd) := rfl

/-- Conjugation on the kernel is the given coefficient action. -/
theorem bilinearSemidirect_conj_kernel (x : BilinearSemidirectExtension α β c hc) (m : Multiplicative M) :
    x * bilinearSemidirectKernel α β c hc m * x⁻¹ =
      bilinearSemidirectKernel α β c hc (β x.right m) := by
  let i := bilinearSemidirectKernel α β c hc
  change x * i m * x⁻¹ = i (β x.right m)
  have h : x * i m = i (β x.right m) * x := by
    apply SemidirectProduct.ext
    · apply CocycleExtension.ext
      · rw [bilinearSemidirect_mul_coefficient, bilinearSemidirect_mul_coefficient]
        change x.left.central + actionAdd β x.right m.toAdd + c x.left.base.toAdd (actionAdd α x.right 0) =
          actionAdd β x.right m.toAdd + actionAdd β 1 x.left.central + c 0 (actionAdd α 1 x.left.base.toAdd)
        simp [add_comm]
      · change x.left.base * α x.right 1 = 1 * α 1 x.left.base
        rw [map_one, map_one, MulAut.one_apply, one_mul, mul_one]
    · change x.right * 1 = 1 * x.right
      rw [one_mul, mul_one]
  rw [h, mul_inv_cancel_right]

/-- For two lifts of pure lamps, the commutator is the antisymmetrization of the cocycle. -/
theorem bilinearSemidirect_commutator_lamps
    (r p : CocycleExtension (bilinearCocycle c)) :
    inverseFirstCommutator
      (SemidirectProduct.inl (φ := bilinearCocycleAction α β c hc) r) (SemidirectProduct.inl p) =
        bilinearSemidirectKernel α β c hc
          (Multiplicative.ofAdd (c r.base.toAdd p.base.toAdd - c p.base.toAdd r.base.toAdd)) := by
  let i := SemidirectProduct.inl (φ := bilinearCocycleAction α β c hc)
  change inverseFirstCommutator (i r) (i p) = _
  have he : inverseFirstCommutator (i r) (i p) = ⁅i r⁻¹, i p⁻¹⁆ := by
    simp only [inverseFirstCommutator, commutatorElement_def, map_inv, inv_inv]
  rw [he, ← map_commutatorElement, bilinearCocycle_commutator]
  change i ⟨c (-r.base.toAdd) (-p.base.toAdd) - c (-p.base.toAdd) (-r.base.toAdd), 1⟩ =
    i ⟨c r.base.toAdd p.base.toAdd - c p.base.toAdd r.base.toAdd, 1⟩
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- The other commutator in the surface defect is the action difference on the kernel. -/
theorem bilinearSemidirect_commutator_kernel (m : Multiplicative M)
    (h : BilinearSemidirectExtension α β c hc) :
    inverseFirstCommutator (bilinearSemidirectKernel α β c hc m) h =
      bilinearSemidirectKernel α β c hc (Multiplicative.ofAdd (actionAdd β h.right⁻¹ m.toAdd - m.toAdd)) := by
  let i := bilinearSemidirectKernel α β c hc
  change inverseFirstCommutator (i m) h = _
  calc
    _ = (i m)⁻¹ * (h⁻¹ * i m * (h⁻¹)⁻¹) := by
      simp only [inverseFirstCommutator, inv_inv, mul_assoc]
    _ = (i m)⁻¹ * i (β h.right⁻¹ m) := by
      rw [bilinearSemidirect_conj_kernel]
      rfl
    _ = _ := by
      rw [← map_inv, ← map_mul]
      congr 1
      apply Multiplicative.toAdd.injective
      change -m.toAdd + actionAdd β h.right⁻¹ m.toAdd = actionAdd β h.right⁻¹ m.toAdd - m.toAdd
      rw [sub_eq_add_neg, add_comm]

/-- The coefficient of the product of the two surface commutators in the equivariant
extension. The second term is exactly the error killed by the first coefficient quotient. -/
theorem bilinearSemidirect_surface_defect (r p : CocycleExtension (bilinearCocycle c))
    (m : Multiplicative M) (h : BilinearSemidirectExtension α β c hc) :
    inverseFirstCommutator
        (SemidirectProduct.inl (φ := bilinearCocycleAction α β c hc) r) (SemidirectProduct.inl p) *
      inverseFirstCommutator (bilinearSemidirectKernel α β c hc m) h =
        bilinearSemidirectKernel α β c hc
          (Multiplicative.ofAdd (c r.base.toAdd p.base.toAdd - c p.base.toAdd r.base.toAdd +
            (actionAdd β h.right⁻¹ m.toAdd - m.toAdd))) := by
  rw [bilinearSemidirect_commutator_lamps, bilinearSemidirect_commutator_kernel, ← map_mul]
  rfl

end HZFormalization
