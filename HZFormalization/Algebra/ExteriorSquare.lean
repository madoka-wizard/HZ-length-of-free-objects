import HZFormalization.Algebra.SeriesTensor
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.FinCases

/-!
# The alternating embedding of the exterior square into the tensor square

Over a characteristic-zero field the exterior square embeds in the tensor square by
antisymmetrization. This transfers the injectivity of the series shift to the exterior square
in the first step of Lemma 5.6.
-/

namespace HZFormalization.ExteriorSquare

open scoped TensorProduct

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]

private def tensorAlternating : U [⋀^Fin 2]→ₗ[K] (U ⊗[K] U) where
  toFun m := m 0 ⊗ₜ[K] m 1 - m 1 ⊗ₜ[K] m 0
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub]
  map_eq_zero_of_eq' := by
    intro m i j h hne
    fin_cases i <;> fin_cases j <;> simp_all

/-- Antisymmetrization in the tensor square. -/
noncomputable def antisym : ⋀[K]^2 U →ₗ[K] U ⊗[K] U :=
  exteriorPower.alternatingMapLinearEquiv tensorAlternating

@[simp] theorem antisym_apply_ιMulti (m : Fin 2 → U) :
    antisym (exteriorPower.ιMulti K 2 m) = m 0 ⊗ₜ[K] m 1 - m 1 ⊗ₜ[K] m 0 := by
  rw [antisym, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The exterior product as a curried bilinear map. -/
noncomputable def wedgeBilinear : U →ₗ[K] U →ₗ[K] ⋀[K]^2 U :=
  ((MultilinearMap.ofSubsingletonₗ K K U (⋀[K]^2 U) (0 : Fin 1)).symm.toLinearMap.comp
    AlternatingMap.toMultilinearMapLM).comp (exteriorPower.ιMulti K 2).curryLeft

@[simp] theorem wedgeBilinear_apply (u v : U) :
    wedgeBilinear (K := K) u v = exteriorPower.ιMulti K 2 ![u, v] := by
  change exteriorPower.ιMulti K 2 (Matrix.vecCons u (fun _ : Fin 1 => v)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem wedgeBilinear_pair (m : Fin 2 → U) :
    wedgeBilinear (K := K) (m 0) (m 1) = exteriorPower.ιMulti K 2 m := by
  rw [wedgeBilinear_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem wedgeBilinear_swap (m : Fin 2 → U) :
    wedgeBilinear (K := K) (m 1) (m 0) = -exteriorPower.ιMulti K 2 m := by
  have h : (![m 1, m 0] : Fin 2 → U) = m ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> simp
  rw [wedgeBilinear_apply, h, AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1)]

/-- Antisymmetrization is injective when the scalar two is nonzero. -/
theorem antisym_injective [CharZero K] : Function.Injective (antisym (K := K) (U := U)) := by
  let wedgeFromTensor : U ⊗[K] U →ₗ[K] ⋀[K]^2 U := TensorProduct.lift wedgeBilinear
  have hcomp : wedgeFromTensor.comp antisym = (2 : K) • LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro m
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, antisym_apply_ιMulti,
      map_sub, wedgeFromTensor, TensorProduct.lift.tmul, LinearMap.smul_apply, LinearMap.id_apply]
    rw [wedgeBilinear_pair, wedgeBilinear_swap, sub_neg_eq_add, two_smul]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.2
  intro w hw
  have hw' := congrArg wedgeFromTensor hw
  change (wedgeFromTensor.comp antisym) w = wedgeFromTensor 0 at hw'
  rw [hcomp, map_zero, LinearMap.smul_apply, LinearMap.id_apply] at hw'
  exact (smul_eq_zero.mp hw').resolve_left (by norm_num)

theorem antisym_map (t : U →ₗ[K] U) (w : ⋀[K]^2 U) :
    antisym (exteriorPower.map 2 t w) = TensorProduct.map t t (antisym w) := by
  have h : antisym.comp (exteriorPower.map 2 t) = (TensorProduct.map t t).comp antisym := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro m
    simp [exteriorPower.map_apply_ιMulti, map_sub]
  exact LinearMap.congr_fun h w

/-- Lemma 5.6, Step 1. The exterior square of multiplication by `1 + X`, minus the identity,
is injective on every embedded space of series on which that multiplication is defined. -/
theorem seriesShift_injective [CharZero K] (e : U →ₗ[K] PowerSeries K) (he : Function.Injective e)
    (t : U →ₗ[K] U) (ht : ∀ u, e (t u) = (1 + PowerSeries.X) * e u) :
    Function.Injective (fun w => exteriorPower.map 2 t w - w) := by
  intro w w' h
  have h' := congrArg (antisym (K := K) (U := U)) h
  simp only [map_sub, antisym_map] at h'
  exact antisym_injective (SeriesTensor.tensorShift_injective e he t ht h')

end HZFormalization.ExteriorSquare
