import HZFormalization.CoordinateTensorInjection
import HZFormalization.PartialCoordinateFractions
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FinCases

/-! # The partial fraction algebra on two coordinates -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors
open OreLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1000000

private def unitSumEquivFinTwo : Unit ⊕ Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun i := if i = 0 then .inl () else .inr ()
  left_inv x := by rcases x with u | u <;> cases u <;> decide
  right_inv i := by fin_cases i <;> decide

section BinaryTensor

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

private def tensorSquareEquivPiTensor :
    (V ⊗[R] V) ≃ₗ[R] (⨂[R] _ : Fin 2, V) :=
  let e := (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => V) ()).symm
  (TensorProduct.congr e e).trans
    ((PiTensorProduct.tmulEquiv R V).trans
      (PiTensorProduct.reindex R (fun _ => V) unitSumEquivFinTwo))

private theorem tensorSquareEquivPiTensor_tmul (x y : V) :
    tensorSquareEquivPiTensor (x ⊗ₜ[R] y) = PiTensorProduct.tprod R ![x, y] := by
  simp only [tensorSquareEquivPiTensor, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_symm_apply', PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.reindex_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

end BinaryTensor

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G] [OreSet (MonoidAlgebra ℚ G)⁰]

attribute [local instance] groupPowerOreSet

local notation "D" => GroupAlgebraOreDivisionRing G
local notation "F" => GroupPowerFraction G (Fin 2)
local notation "K" => groupPowerPartialSubalgebra G (Fin 2)
local notation "a(" i ")" => groupPowerFractionPointAlgHom G (i : Fin 2)

/-- The product of the two factor embeddings on the tensor square of the fraction ring. -/
def binaryFractionTensor : (D ⊗[ℚ] D) →ₐ[ℚ] F :=
  Algebra.TensorProduct.lift a(0) a(1)
    (commute_groupPowerFractionPointMap_of_ne G (by decide : (0 : Fin 2) ≠ 1))

@[simp] theorem binaryFractionTensor_tmul (x y : D) :
    binaryFractionTensor G (x ⊗ₜ[ℚ] y) = a(0) x * a(1) y := rfl

theorem binaryFractionTensor_injective : Function.Injective (binaryFractionTensor G) := by
  have h : (binaryFractionTensor G).toLinearMap =
      (coordinateFractionTensor G 2).toLinearMap.comp tensorSquareEquivPiTensor.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    change binaryFractionTensor G (x ⊗ₜ[ℚ] y) =
      coordinateFractionTensor G 2 (tensorSquareEquivPiTensor (x ⊗ₜ[ℚ] y))
    rw [binaryFractionTensor_tmul, tensorSquareEquivPiTensor_tmul, coordinateFractionTensor_tprod]
    change a(0) x * a(1) y = a(0) x * (a(1) y * 1)
    rw [mul_one]
  rw [← AlgHom.coe_toLinearMap, h]
  exact (coordinateFractionTensor_injective G 2).comp tensorSquareEquivPiTensor.injective

private theorem singletonFractionPoint_surjective :
    Function.Surjective (groupPowerFractionPointMap G (Unit.unit : Unit)) := by
  let f := MonoidHom.mulSingle (fun _ : Unit => G) ()
  let g := Pi.evalMonoidHom (fun _ : Unit => G) ()
  have hf := Pi.mulSingle_injective (M := fun _ : Unit => G) ()
  have hg : Function.Injective g := fun x y h => funext fun j => by cases j; exact h
  have hfg : f.comp g = MonoidHom.id (Unit → G) := by
    apply MonoidHom.ext
    intro x
    funext j
    cases j
    exact Pi.mulSingle_eq_same (M := fun _ : Unit => G) () (x ())
  intro y
  refine ⟨groupAlgebraOreMap g hg y, ?_⟩
  have hM : groupAlgebraOreMap (f.comp g) (hf.comp hg) = RingHom.id _ := by
    convert groupAlgebraOreMap_id (G := Unit → G) using 2
  exact DFunLike.congr_fun ((groupAlgebraOreMap_comp g hg f hf).symm.trans hM) y

private theorem properBinaryCoordinateFraction_mem_range {x : F}
    (hx : x ∈ properCoordinateFractions G (Fin 2)) : x ∈ (binaryFractionTensor G).range := by
  obtain ⟨s, hs, y, rfl⟩ := hx
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem s).mp hs
  obtain ⟨i, hi⟩ := exists_ne j
  have hsi (z : s) : z.val = i := by
    apply Fin.ext
    have h₁ : z.val.val ≠ j.val := fun h => hj (Fin.ext h ▸ z.property)
    have h₂ : i.val ≠ j.val := fun h => hi (Fin.ext h)
    have hz := z.val.isLt
    have hj' := j.isLt
    have hi' := i.isLt
    omega
  let p : s ↪ Unit := ⟨fun _ => (), fun z w _ => Subtype.ext ((hsi z).trans (hsi w).symm)⟩
  let q : Unit ↪ Fin 2 := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have he : Function.Embedding.subtype (· ∈ s) = p.trans q := by
    apply Function.Embedding.ext
    exact hsi
  obtain ⟨v, hv⟩ := singletonFractionPoint_surjective G (groupPowerFractionMap G p y)
  have hy : groupPowerFractionAlgHom G (Function.Embedding.subtype (· ∈ s)) y = a(i) v := by
    change groupPowerFractionMap G (Function.Embedding.subtype (· ∈ s)) y = groupPowerFractionPointMap G i v
    rw [he, groupPowerFractionMap_trans]
    change groupPowerFractionMap G q (groupPowerFractionMap G p y) = _
    rw [← hv, ← RingHom.comp_apply, groupPowerFractionMap_pointMap]
    rfl
  rw [hy]
  fin_cases i
  · refine ⟨v ⊗ₜ[ℚ] 1, ?_⟩
    change binaryFractionTensor G (v ⊗ₜ[ℚ] 1) = a(0) v
    rw [binaryFractionTensor_tmul, map_one, mul_one]
  · refine ⟨1 ⊗ₜ[ℚ] v, ?_⟩
    change binaryFractionTensor G (1 ⊗ₜ[ℚ] v) = a(1) v
    rw [binaryFractionTensor_tmul, map_one, one_mul]

theorem binaryFractionTensor_range : (binaryFractionTensor G).range = K := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change binaryFractionTensor G x ∈ K
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero (binaryFractionTensor G)).symm ▸ (K).zero_mem
    | tmul x y =>
      rw [binaryFractionTensor_tmul]
      exact (K).mul_mem (groupPowerPartialSubalgebra_point_mem G 0 x)
        (groupPowerPartialSubalgebra_point_mem G 1 y)
    | add x y hx hy =>
      rw [map_add]
      exact (K).add_mem hx hy
  · exact Algebra.adjoin_le (fun _ h => properBinaryCoordinateFraction_mem_range G h)

/-- The two-factor partial Ore algebra is the tensor square of the single-factor division ring. -/
def binaryFractionTensorEquiv : (D ⊗[ℚ] D) ≃ₐ[ℚ] K :=
  (AlgEquiv.ofInjective _ (binaryFractionTensor_injective G)).trans
    (Subalgebra.equivOfEq _ _ (binaryFractionTensor_range G))

@[simp] theorem binaryFractionTensorEquiv_val (x : D ⊗[ℚ] D) :
    (binaryFractionTensorEquiv G x : F) = binaryFractionTensor G x := rfl

end
end HZFormalization
