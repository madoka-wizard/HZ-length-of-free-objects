import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.FinCases

/-! # The two pure summands and the mixed summand of an exterior square -/

namespace HZFormalization.ExteriorSquareProduct

open scoped TensorProduct

variable (R : Type*) [CommRing R]

section Wedge

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]

/-- The bilinear exterior product in degree two. -/
noncomputable def wedge : V →ₗ[R] V →ₗ[R] ⋀[R]^2 V :=
  ((MultilinearMap.ofSubsingletonₗ R R V (⋀[R]^2 V) (0 : Fin 1)).symm.toLinearMap.comp
    AlternatingMap.toMultilinearMapLM).comp (exteriorPower.ιMulti R 2).curryLeft

theorem wedge_apply (x y : V) : wedge R x y = exteriorPower.ιMulti R 2 ![x, y] := by
  change exteriorPower.ιMulti R 2 (Matrix.vecCons x (fun _ : Fin 1 => y)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem wedge_swap (x y : V) : wedge R y x = -wedge R x y := by
  have h : (![y, x] : Fin 2 → V) = ![x, y] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [wedge_apply, wedge_apply, h, AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1)]

@[simp] theorem map_wedge (f : V →ₗ[R] W) (x y : V) :
    exteriorPower.map 2 f (wedge R x y) = wedge R (f x) (f y) := by
  rw [wedge_apply, wedge_apply, exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem linearMap_ext_on_wedge {f g : (⋀[R]^2 V) →ₗ[R] W}
    (h : ∀ x y, f (wedge R x y) = g (wedge R x y)) : f = g := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro m
  change f (exteriorPower.ιMulti R 2 m) = g (exteriorPower.ιMulti R 2 m)
  have hm : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  simpa only [wedge_apply, ← hm] using h (m 0) (m 1)

end Wedge

variable (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

private def mixedAlternating : (M × N) [⋀^Fin 2]→ₗ[R] M ⊗[R] N where
  toFun v := (v 0).1 ⊗ₜ[R] (v 1).2 - (v 1).1 ⊗ₜ[R] (v 0).2
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub]
  map_eq_zero_of_eq' := by
    intro v i j h hne
    fin_cases i <;> fin_cases j <;> simp_all

/-- The projection of the exterior square onto the mixed tensor product. -/
noncomputable def mixedProjection : (⋀[R]^2 (M × N)) →ₗ[R] M ⊗[R] N :=
  exteriorPower.alternatingMapLinearEquiv (mixedAlternating R M N)

@[simp] theorem mixedProjection_wedge (x y : M × N) :
    mixedProjection R M N (wedge R x y) = x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2 := by
  rw [mixedProjection, wedge_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Inclusion of the mixed tensor product in the exterior square. -/
noncomputable def mixedInclusion : M ⊗[R] N →ₗ[R] ⋀[R]^2 (M × N) :=
  TensorProduct.lift ((wedge R).compl₁₂ (LinearMap.inl R M N) (LinearMap.inr R M N))

@[simp] theorem mixedInclusion_tmul (x : M) (y : N) :
    mixedInclusion R M N (x ⊗ₜ[R] y) = wedge R (x, 0) (0, y) := rfl

private noncomputable def toSummands : (⋀[R]^2 (M × N)) →ₗ[R] (⋀[R]^2 M) × (M ⊗[R] N) × (⋀[R]^2 N) :=
  (exteriorPower.map 2 (LinearMap.fst R M N)).prod
    ((mixedProjection R M N).prod (exteriorPower.map 2 (LinearMap.snd R M N)))

private theorem toSummands_wedge (x y : M × N) :
    toSummands R M N (wedge R x y) =
      (wedge R x.1 y.1, x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2, wedge R x.2 y.2) := by
  change (exteriorPower.map 2 (LinearMap.fst R M N) (wedge R x y), mixedProjection R M N (wedge R x y),
    exteriorPower.map 2 (LinearMap.snd R M N) (wedge R x y)) = _
  rw [map_wedge, map_wedge, mixedProjection_wedge]
  rfl

private noncomputable def fromSummands : (⋀[R]^2 M) × (M ⊗[R] N) × (⋀[R]^2 N) →ₗ[R] ⋀[R]^2 (M × N) :=
  (exteriorPower.map 2 (LinearMap.inl R M N)).coprod
    ((mixedInclusion R M N).coprod (exteriorPower.map 2 (LinearMap.inr R M N)))

/-- The exterior square of a pair of modules splits into the two exterior
squares and the mixed tensor product. -/
noncomputable def equiv : (⋀[R]^2 (M × N)) ≃ₗ[R] (⋀[R]^2 M) × (M ⊗[R] N) × (⋀[R]^2 N) := by
  let i₁ := exteriorPower.map 2 (LinearMap.inl R M N)
  let i₂ := exteriorPower.map 2 (LinearMap.inr R M N)
  let t := toSummands R M N
  have h₁ : t.comp i₁ = LinearMap.inl R _ _ := by
    apply linearMap_ext_on_wedge R
    intro x y
    change t (exteriorPower.map 2 (LinearMap.inl R M N) (wedge R x y)) = (wedge R x y, 0, 0)
    rw [map_wedge, toSummands_wedge]
    simp
  have h₂ : t.comp i₂ = (LinearMap.inr R _ _).comp (LinearMap.inr R _ _) := by
    apply linearMap_ext_on_wedge R
    intro x y
    change t (exteriorPower.map 2 (LinearMap.inr R M N) (wedge R x y)) = (0, 0, wedge R x y)
    rw [map_wedge, toSummands_wedge]
    simp
  have hm : t.comp (mixedInclusion R M N) = (LinearMap.inr R _ _).comp (LinearMap.inl R _ _) := by
    apply TensorProduct.ext'
    intro x y
    change t (mixedInclusion R M N (x ⊗ₜ[R] y)) = (0, x ⊗ₜ[R] y, 0)
    rw [mixedInclusion_tmul, toSummands_wedge]
    simp
  refine LinearEquiv.ofLinear t (fromSummands R M N) ?_ ?_
  · apply LinearMap.ext
    rintro ⟨x, y, z⟩
    change t (i₁ x + (mixedInclusion R M N y + i₂ z)) = (x, y, z)
    rw [map_add, map_add]
    change (t.comp i₁) x + ((t.comp (mixedInclusion R M N)) y + (t.comp i₂) z) = _
    rw [h₁, hm, h₂]
    change (x, 0, 0) + ((0, y, 0) + (0, 0, z)) = _
    simp
  · apply linearMap_ext_on_wedge R
    intro x y
    change fromSummands R M N (t (wedge R x y)) = wedge R x y
    rw [toSummands_wedge]
    change i₁ (wedge R x.1 y.1) +
      (mixedInclusion R M N (x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2) + i₂ (wedge R x.2 y.2)) = _
    rw [map_sub, mixedInclusion_tmul, mixedInclusion_tmul]
    change exteriorPower.map 2 (LinearMap.inl R M N) (wedge R x.1 y.1) +
      ((wedge R (x.1, 0) (0, y.2) - wedge R (y.1, 0) (0, x.2)) +
        exteriorPower.map 2 (LinearMap.inr R M N) (wedge R x.2 y.2)) = _
    rw [map_wedge, map_wedge]
    have hp (v : M × N) : v = (v.1, 0) + (0, v.2) := by simp
    conv_rhs => rw [hp x, hp y]
    simp only [map_add, LinearMap.add_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    rw [wedge_swap R (y.1, 0) (0, x.2)]
    abel

@[simp] theorem equiv_wedge (x y : M × N) :
    equiv R M N (wedge R x y) =
      (wedge R x.1 y.1, x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2, wedge R x.2 y.2) :=
  toSummands_wedge R M N x y

/-- A componentwise map acts on the mixed summand by its tensor product. -/
theorem equiv_map_prodMap {M' N' : Type*} [AddCommGroup M'] [AddCommGroup N']
    [Module R M'] [Module R N'] (f : M →ₗ[R] M') (g : N →ₗ[R] N') (z : ⋀[R]^2 (M × N)) :
    equiv R M' N' (exteriorPower.map 2 (f.prodMap g) z) =
      (exteriorPower.map 2 f (equiv R M N z).1,
        TensorProduct.map f g (equiv R M N z).2.1,
        exteriorPower.map 2 g (equiv R M N z).2.2) := by
  let F := (exteriorPower.map 2 f).prodMap ((TensorProduct.map f g).prodMap (exteriorPower.map 2 g))
  have h : (equiv R M' N').toLinearMap.comp (exteriorPower.map 2 (f.prodMap g)) =
      F.comp (equiv R M N).toLinearMap := by
    apply linearMap_ext_on_wedge R
    intro x y
    change equiv R M' N' (exteriorPower.map 2 (f.prodMap g) (wedge R x y)) =
      F (equiv R M N (wedge R x y))
    rw [map_wedge, equiv_wedge, equiv_wedge]
    apply Prod.ext (map_wedge R f x.1 y.1).symm
    apply Prod.ext ?_ (map_wedge R g x.2 y.2).symm
    change f x.1 ⊗ₜ[R] g y.2 - f y.1 ⊗ₜ[R] g x.2 =
      TensorProduct.map f g (x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2)
    rw [map_sub]
    rfl
  exact LinearMap.congr_fun h z

/-- Exchanging the two factors exchanges the pure summands and negates the
tensor swap on the mixed summand. -/
theorem equiv_map_swap (z : ⋀[R]^2 (M × N)) :
    equiv R N M (exteriorPower.map 2 (LinearEquiv.prodComm R M N).toLinearMap z) =
      ((equiv R M N z).2.2, -(TensorProduct.comm R M N (equiv R M N z).2.1), (equiv R M N z).1) := by
  let p₁ := LinearMap.fst R (⋀[R]^2 M) ((M ⊗[R] N) × (⋀[R]^2 N))
  let p₂ := LinearMap.snd R (⋀[R]^2 M) ((M ⊗[R] N) × (⋀[R]^2 N))
  let mid := (LinearMap.fst R (M ⊗[R] N) (⋀[R]^2 N)).comp p₂
  let last := (LinearMap.snd R (M ⊗[R] N) (⋀[R]^2 N)).comp p₂
  let F := last.prod (((-(TensorProduct.comm R M N).toLinearMap).comp mid).prod p₁)
  have h : (equiv R N M).toLinearMap.comp (exteriorPower.map 2 (LinearEquiv.prodComm R M N).toLinearMap) =
      F.comp (equiv R M N).toLinearMap := by
    apply linearMap_ext_on_wedge R
    intro x y
    change equiv R N M (exteriorPower.map 2 (LinearEquiv.prodComm R M N).toLinearMap (wedge R x y)) =
      F (equiv R M N (wedge R x y))
    rw [map_wedge, equiv_wedge, equiv_wedge]
    change (wedge R x.2 y.2, x.2 ⊗ₜ[R] y.1 - y.2 ⊗ₜ[R] x.1, wedge R x.1 y.1) =
      (wedge R x.2 y.2, -(TensorProduct.comm R M N (x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2)), wedge R x.1 y.1)
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change x.2 ⊗ₜ[R] y.1 - y.2 ⊗ₜ[R] x.1 = -(TensorProduct.comm R M N (x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2))
    rw [map_sub]
    exact (neg_sub _ _).symm
  exact LinearMap.congr_fun h z

end HZFormalization.ExteriorSquareProduct
