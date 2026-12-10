import HZFormalization.SemidirectGroupAlgebraCoinvariants
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Normal-factor coinvariants of free modules and split submodules -/

namespace HZFormalization

open scoped BigOperators

noncomputable section

variable {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)

local notation "B" => N ⋊[φ] G
local notation "S" => MonoidAlgebra ℚ B
local notation "A" => MonoidAlgebra ℚ G

/-- Rational coinvariant relations for the normal factor of a semidirect product. -/
def normalFactorRelations (M : Type*) [AddCommGroup M] [Module ℚ M] [Module S M] : Submodule ℚ M :=
  Submodule.span ℚ (Set.range fun (p : N × M) => MonoidAlgebra.of ℚ B (SemidirectProduct.inl p.1) • p.2 - p.2)

theorem map_mem_normalFactorRelations {M W : Type*} [AddCommGroup M] [Module ℚ M] [Module S M]
    [IsScalarTower ℚ S M] [AddCommGroup W] [Module ℚ W] [Module S W] [IsScalarTower ℚ S W]
    (f : M →ₗ[S] W) {x : M} (hx : x ∈ normalFactorRelations φ M) : f x ∈ normalFactorRelations φ W := by
  have h : normalFactorRelations φ M ≤ (normalFactorRelations φ W).comap (f.restrictScalars ℚ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n, y⟩, rfl⟩
    change f (MonoidAlgebra.of ℚ B (SemidirectProduct.inl n) • y - y) ∈ normalFactorRelations φ W
    rw [map_sub, map_smul]
    exact Submodule.subset_span ⟨(n, f y), rfl⟩
  exact h hx

/-- The quotient-factor projection applied to every coefficient of a free module. -/
def normalFactorFreeProjection (ι : Type*) : (ι →₀ S) →ₗ[ℚ] ι →₀ A :=
  Finsupp.mapRange.linearMap (semidirectGroupAlgebraProjection φ).toLinearMap

@[simp] theorem normalFactorFreeProjection_apply (ι : Type*) (x : ι →₀ S) (i : ι) :
    normalFactorFreeProjection φ ι x i = semidirectGroupAlgebraProjection φ (x i) := rfl

theorem normalFactorFreeProjection_ker (ι : Type*) :
    (normalFactorFreeProjection φ ι).ker = normalFactorRelations φ (ι →₀ S) := by
  classical
  apply le_antisymm
  · intro x hx
    have hcoeff (i : ι) : x i ∈ normalFactorRelations φ S := by
      change x i ∈ semidirectGroupAlgebraNormalRelations φ
      rw [← semidirectGroupAlgebraProjection_ker]
      change semidirectGroupAlgebraProjection φ (x i) = 0
      exact congrArg (fun f : ι →₀ A => f i) (show normalFactorFreeProjection φ ι x = 0 from hx)
    have hsum : x = ∑ i ∈ x.support, Finsupp.single i (x i) := (Finsupp.sum_single x).symm
    rw [hsum]
    exact (normalFactorRelations φ (ι →₀ S)).sum_mem fun i _ =>
      map_mem_normalFactorRelations φ (Finsupp.lsingle (R := S) i) (hcoeff i)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨n, x⟩, rfl⟩
    change normalFactorFreeProjection φ ι (MonoidAlgebra.of ℚ B (SemidirectProduct.inl n) • x - x) = 0
    apply Finsupp.ext
    intro i
    simp only [normalFactorFreeProjection_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      map_sub, map_mul, semidirectGroupAlgebraProjection_of, Finsupp.zero_apply]
    change (1 : A) * semidirectGroupAlgebraProjection φ (x i) - semidirectGroupAlgebraProjection φ (x i) = 0
    rw [one_mul, sub_self]

/-- A split inclusion into a free module detects the normal-factor coinvariants via the quotient projection. -/
theorem normalFactorFreeProjection_comp_split_ker {M : Type*} [AddCommGroup M] [Module ℚ M] [Module S M]
    [IsScalarTower ℚ S M] (ι : Type*) (j : M →ₗ[S] (ι →₀ S)) (p : (ι →₀ S) →ₗ[S] M)
    (h : p.comp j = LinearMap.id) :
    ((normalFactorFreeProjection φ ι).comp (j.restrictScalars ℚ)).ker = normalFactorRelations φ M := by
  ext x
  change j x ∈ (normalFactorFreeProjection φ ι).ker ↔ _
  rw [normalFactorFreeProjection_ker]
  refine ⟨fun hx => ?_, map_mem_normalFactorRelations φ j⟩
  have hx' := map_mem_normalFactorRelations φ p hx
  have hpx : p (j x) = x := DFunLike.congr_fun h x
  rwa [hpx] at hx'

end
end HZFormalization
