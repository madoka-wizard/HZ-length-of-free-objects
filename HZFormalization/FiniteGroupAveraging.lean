import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.BigOperators

/-! # Finite group averaging on a projective module -/

namespace HZFormalization

open scoped BigOperators

noncomputable section

variable {R M G : Type*} [Ring R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  [Group G] [Fintype G]

/-- The submodule fixed by a finite group of linear automorphisms. -/
def finiteGroupFixedSubmodule (ρ : G →* Module.End R M) : Submodule R M where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' g := map_zero (ρ g)
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' a x hx g := by rw [map_smul, hx g]

private def centralRatScale (q : ℚ) : Module.End R M where
  toFun x := (algebraMap ℚ R q) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' a x := by
    change (algebraMap ℚ R q) • (a • x) = a • ((algebraMap ℚ R q) • x)
    rw [smul_smul, smul_smul, Algebra.commutes]

/-- The average of the actions of all elements of the finite group. -/
def finiteGroupAverage (ρ : G →* Module.End R M) : Module.End R M :=
  (centralRatScale ((Fintype.card G : ℚ)⁻¹)).comp (∑ g, ρ g)

theorem finiteGroupAverage_mem_fixed (ρ : G →* Module.End R M) (x : M) :
    finiteGroupAverage ρ x ∈ finiteGroupFixedSubmodule ρ := by
  intro h
  change ρ h ((algebraMap ℚ R ((Fintype.card G : ℚ)⁻¹)) • (∑ g, ρ g) x) =
    (algebraMap ℚ R ((Fintype.card G : ℚ)⁻¹)) • (∑ g, ρ g) x
  simp only [map_smul, LinearMap.sum_apply, map_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro g
  exact (DFunLike.congr_fun (map_mul ρ h g) x).symm

theorem finiteGroupAverage_eq_of_mem_fixed (ρ : G →* Module.End R M) {x : M}
    (hx : x ∈ finiteGroupFixedSubmodule ρ) : finiteGroupAverage ρ x = x := by
  change (algebraMap ℚ R ((Fintype.card G : ℚ)⁻¹)) • (∑ g, ρ g) x = x
  rw [LinearMap.sum_apply]
  have hs : (∑ g : G, ρ g x) = (Fintype.card G) • x := by
    simp only [show ∀ g, ρ g x = x from hx, Finset.sum_const, Finset.card_univ]
  rw [hs, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), map_one, one_smul]

/-- The fixed submodule of a projective module is projective, by the averaging retraction. -/
theorem projective_finiteGroupFixedSubmodule (ρ : G →* Module.End R M) [Module.Projective R M] :
    Module.Projective R (finiteGroupFixedSubmodule ρ) := by
  let p := finiteGroupFixedSubmodule ρ
  let r := (finiteGroupAverage ρ).codRestrict p (finiteGroupAverage_mem_fixed ρ)
  apply Module.Projective.of_split p.subtype r
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact finiteGroupAverage_eq_of_mem_fixed ρ x.property

end
end HZFormalization
