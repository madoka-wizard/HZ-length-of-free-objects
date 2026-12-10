import HZFormalization.DetectionSurfaceDefect

/-! # Maps from the detection extension to a split group -/

namespace HZFormalization

variable {V M N B : Type*}
  [AddCommGroup V] [AddCommGroup M] [AddCommGroup N] [Group B]

/-- An equivariant homomorphism that kills the cocycle gives a homomorphism on the
coefficient and shift coordinates. This is the map used in the last step of Proposition 6.20. -/
def bilinearSemidirectCoefficientMap
    (α : B →* MulAut (Multiplicative V)) (β : B →* MulAut (Multiplicative M))
    (β' : B →* MulAut (Multiplicative N)) (c : V →ₗ[ℤ] V →ₗ[ℤ] M)
    (hc : BilinearCocycleEquivariant α β c)
    (f : M →+ N) (he : ∀ b m, f (actionAdd β b m) = actionAdd β' b (f m))
    (hf : ∀ x y, f (c x y) = 0) :
    BilinearSemidirectExtension α β c hc →* Multiplicative N ⋊[β'] B where
  toFun g := ⟨Multiplicative.ofAdd (f g.left.central), g.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd (map_zero f)
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change f (g * h).left.central = f g.left.central + actionAdd β' g.right (f h.left.central)
      rw [bilinearSemidirect_mul_coefficient, map_add, map_add, he, hf, add_zero]
    · rfl

variable [Module ℚ V] [Module ℚ M] [Module ℚ N]

/-- The specialization of the coefficient map to equation (6.10). -/
noncomputable def detectionCoefficientMap
    (α : B →* MulAut (Multiplicative V)) (β : B →* MulAut (Multiplicative M))
    (β' : B →* MulAut (Multiplicative N)) (j : (⋀[ℚ]^2 V) →ₗ[ℚ] M)
    (hc : BilinearCocycleEquivariant α β (detectionHalfPairing j))
    (f : M →+ N) (he : ∀ b m, f (actionAdd β b m) = actionAdd β' b (f m))
    (hf : ∀ w, f (j w) = 0) :
    DetectionExtension α β j hc →* Multiplicative N ⋊[β'] B :=
  bilinearSemidirectCoefficientMap α β β' (detectionHalfPairing j) hc f he (by
    intro x y
    rw [detectionHalfPairing_apply, map_rat_smul f, hf, smul_zero])

end HZFormalization
