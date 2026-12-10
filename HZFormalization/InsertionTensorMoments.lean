import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.PiTensorProduct

/-! # Separating finitely supported weights by diagonal tensor moments -/

namespace HZFormalization

open scoped BigOperators TensorProduct

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- One rational linear form separates the distinct vectors of a finite family. -/
theorem exists_dual_injective_on_finite_family {ι : Type*} [Finite ι] (x : ι → V)
    (hx : Function.Injective x) : ∃ l : V →ₗ[ℚ] ℚ, Function.Injective (l ∘ x) := by
  let δ (p : {p : ι × ι // p.1 ≠ p.2}) := x p.val.1 - x p.val.2
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) δ
    (fun p => sub_ne_zero.mpr (fun h => p.property (hx h)))
  refine ⟨l, fun i j h => ?_⟩
  by_contra hne
  have hc := hl ⟨(i, j), hne⟩
  exact hc (by change l (x i - x j) = 0; rw [map_sub, sub_eq_zero]; exact h)

/-- Distinct vectors and nonzero finite weights have a nonzero diagonal tensor moment.
The Vandermonde argument only needs degrees below the size of the family. -/
theorem exists_nonzero_diagonalTensorMoment {m : ℕ} (p : Fin m → V) (hp : Function.Injective p)
    (a : Fin m → ℚ) (ha : a ≠ 0) :
    ∃ d : Fin m, (∑ j : Fin m, a j • PiTensorProduct.tprod ℚ (fun _ : Fin (d : ℕ) => p j)) ≠ 0 := by
  obtain ⟨l, hl⟩ := exists_dual_injective_on_finite_family p hp
  by_contra! h
  apply ha
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hl
  intro d
  let f := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ (Fin (d : ℕ)) ℚ).compLinearMap (fun _ => l))
  have hf := congrArg f (h d)
  simpa only [f, map_sum, map_smul, map_zero, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Function.comp_apply] using hf

end
end HZFormalization
