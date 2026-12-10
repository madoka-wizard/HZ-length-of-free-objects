import HZFormalization.Algebra.ExteriorSquareProduct

/-! # The universal map from the exterior square of an alternating bilinear pairing -/

namespace HZFormalization.ExteriorSquareProduct

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]

/-- Lift an alternating bilinear pairing out of the exterior square. -/
noncomputable def lift (b : V →ₗ[R] V →ₗ[R] W) (hb : ∀ x, b x x = 0) : (⋀[R]^2 V) →ₗ[R] W :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun m := b (m 0) (m 1)
      map_update_add' := by
        intro _ m i x y
        fin_cases i <;> simp [map_add, LinearMap.add_apply]
      map_update_smul' := by
        intro _ m i c x
        fin_cases i <;> simp [map_smul, LinearMap.smul_apply]
      map_eq_zero_of_eq' := by
        intro m i j hij hne
        fin_cases i <;> fin_cases j <;> simp_all }

@[simp] theorem lift_wedge (b : V →ₗ[R] V →ₗ[R] W) (hb : ∀ x, b x x = 0) (x y : V) :
    lift b hb (wedge R x y) = b x y := by
  rw [lift, wedge_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

@[simp] theorem wedge_self (x : V) : wedge R x x = 0 := by
  rw [wedge_apply]
  exact (exteriorPower.ιMulti R 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

end HZFormalization.ExteriorSquareProduct
