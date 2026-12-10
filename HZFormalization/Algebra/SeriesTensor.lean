import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Tensor products of univariate series in independent variables

An iterated formal power series ring realizes the bivariate ring in the first step of Lemma 5.6
of *On the hidden life of solvable groups*. Extracting an outer coefficient reduces to applying
the corresponding coefficient functional to the right tensor factor.
-/

namespace HZFormalization.SeriesTensor

open scoped TensorProduct

variable (K : Type*) [Field K]

/-- Bivariate series with the first variable in the coefficient ring. -/
abbrev Biseries := PowerSeries (PowerSeries K)

/-- Place a series in the first variable. -/
noncomputable def firstVariable : PowerSeries K →ₐ[K] Biseries K where
  __ := PowerSeries.C
  commutes' _ := PowerSeries.algebraMap_apply.symm

/-- Place a series in the second variable by making each coefficient constant. -/
noncomputable def secondVariable : PowerSeries K →ₐ[K] Biseries K :=
  PowerSeries.mapAlgHom (Algebra.ofId K (PowerSeries K))

theorem firstVariable_apply (f : PowerSeries K) : firstVariable K f = PowerSeries.C f := rfl

theorem secondVariable_apply (f : PowerSeries K) :
    secondVariable K f = PowerSeries.map PowerSeries.C f := by
  simp [secondVariable, PowerSeries.mapAlgHom_apply]

variable {K} {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Multiply the two embedded univariate series after separating their variables. -/
noncomputable def toBiseries (e₁ : U →ₗ[K] PowerSeries K) (e₂ : V →ₗ[K] PowerSeries K) :
    U ⊗[K] V →ₗ[K] Biseries K :=
  TensorProduct.lift ((LinearMap.mul K (Biseries K)).compl₁₂
    ((firstVariable K).toLinearMap.comp e₁) ((secondVariable K).toLinearMap.comp e₂))

@[simp] theorem toBiseries_tmul (e₁ : U →ₗ[K] PowerSeries K) (e₂ : V →ₗ[K] PowerSeries K)
    (u : U) (v : V) : toBiseries e₁ e₂ (u ⊗ₜ[K] v) =
      firstVariable K (e₁ u) * secondVariable K (e₂ v) := rfl

private noncomputable def slice (e₂ : V →ₗ[K] PowerSeries K) (n : ℕ) : U ⊗[K] V →ₗ[K] U :=
  (TensorProduct.rid K U).toLinearMap.comp (((PowerSeries.coeff n).comp e₂).lTensor U)

private theorem coeff_toBiseries (e₁ : U →ₗ[K] PowerSeries K) (e₂ : V →ₗ[K] PowerSeries K)
    (n : ℕ) (z : U ⊗[K] V) : PowerSeries.coeff n (toBiseries e₁ e₂ z) = e₁ (slice e₂ n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [toBiseries_tmul, firstVariable_apply, secondVariable_apply]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
    simp [slice, Algebra.smul_def, mul_comm]
  | add z w hz hw => simp [map_add, hz, hw]

/-- The separated-variable map is injective for two embedded spaces of series. -/
theorem toBiseries_injective (e₁ : U →ₗ[K] PowerSeries K) (e₂ : V →ₗ[K] PowerSeries K)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂) :
    Function.Injective (toBiseries e₁ e₂) := by
  classical
  let basis := Module.Free.chooseBasis K U
  let repr := TensorProduct.equivFinsuppOfBasisLeft (N := V) basis
  have coord_slice (z : U ⊗[K] V) (i : Module.Free.ChooseBasisIndex K U) (n : ℕ) :
      PowerSeries.coeff n (e₂ (repr z i)) = basis.coord i (slice e₂ n z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp [repr]
    | tmul u v =>
      simp [repr, slice, Module.Basis.coord_apply, mul_comm]
    | add z w hz hw => simp [map_add, Finsupp.add_apply, hz, hw]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.2
  intro z hz
  have hslice (n : ℕ) : slice e₂ n z = 0 := by
    apply h₁
    simpa [hz] using (coeff_toBiseries e₁ e₂ n z).symm
  apply repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  apply h₂
  apply PowerSeries.ext
  intro n
  simp [coord_slice, hslice]

theorem toBiseries_map_mul (e₁ : U →ₗ[K] PowerSeries K) (e₂ : V →ₗ[K] PowerSeries K)
    (t₁ : U →ₗ[K] U) (t₂ : V →ₗ[K] V) (q₁ q₂ : PowerSeries K)
    (ht₁ : ∀ u, e₁ (t₁ u) = q₁ * e₁ u) (ht₂ : ∀ v, e₂ (t₂ v) = q₂ * e₂ v)
    (z : U ⊗[K] V) : toBiseries e₁ e₂ (TensorProduct.map t₁ t₂ z) =
      (firstVariable K q₁ * secondVariable K q₂) * toBiseries e₁ e₂ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [TensorProduct.map_tmul, toBiseries_tmul, ht₁, ht₂, map_mul]
    ac_rfl
  | add z w hz hw => simp [map_add, hz, hw, mul_add]

/-- The multiplier obtained by applying multiplication by `1 + X` in both variables
and then subtracting the identity. -/
noncomputable def shiftMultiplier (K : Type*) [Field K] : Biseries K :=
  firstVariable K (1 + PowerSeries.X) * secondVariable K (1 + PowerSeries.X) - 1

theorem shiftMultiplier_ne_zero (K : Type*) [Field K] : shiftMultiplier K ≠ 0 := by
  intro hz
  have hcoeff := congrArg (PowerSeries.coeff (R := PowerSeries K) 0) hz
  have hconstant : PowerSeries.coeff 0 (shiftMultiplier K) = PowerSeries.X := by
    simp [shiftMultiplier, firstVariable_apply, secondVariable_apply]
  rw [hconstant, map_zero] at hcoeff
  exact PowerSeries.X_ne_zero hcoeff

/-- The two-variable shift minus the identity is injective on any embedded space of series. -/
theorem tensorShift_injective (e : U →ₗ[K] PowerSeries K) (he : Function.Injective e)
    (t : U →ₗ[K] U) (ht : ∀ u, e (t u) = (1 + PowerSeries.X) * e u) :
    Function.Injective (fun z => TensorProduct.map t t z - z) := by
  intro z w h
  have h' := congrArg (toBiseries e e) h
  simp only [map_sub, toBiseries_map_mul e e t t _ _ ht ht] at h'
  apply toBiseries_injective e e he he
  apply mul_left_cancel₀ (shiftMultiplier_ne_zero K)
  simpa only [shiftMultiplier, sub_mul, one_mul] using h'

end HZFormalization.SeriesTensor
