import HZFormalization.PartialCoordinateBinaryTensor

/-! # Reindexing partial fractions and the binary tensor comparison -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors
open OreLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 900000

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G]
attribute [local instance] groupPowerOreSet

variable {I J : Type*}

/-- Reindexing preserves the partial fraction algebra. -/
def partialCoordinateReindexEquiv (e : I ≃ J) :
    groupPowerPartialSubalgebra G I ≃ₐ[ℚ] groupPowerPartialSubalgebra G J := by
  let f : groupPowerPartialSubalgebra G I →ₐ[ℚ] groupPowerPartialSubalgebra G J :=
    ((groupPowerFractionAlgHom G e.toEmbedding).comp (groupPowerPartialSubalgebra G I).val).codRestrict _
      (fun x => groupPowerPartialSubalgebra_preserved G e.toEmbedding x.property)
  apply AlgEquiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    apply groupPowerFractionMap_injective G e.toEmbedding
    exact congrArg Subtype.val h
  · intro y
    let x : groupPowerPartialSubalgebra G I :=
      ⟨groupPowerFractionAlgHom G e.symm.toEmbedding y,
        groupPowerPartialSubalgebra_preserved G e.symm.toEmbedding y.property⟩
    refine ⟨x, Subtype.ext ?_⟩
    have he : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl J := by
      apply Function.Embedding.ext
      exact e.apply_symm_apply
    have h := (groupPowerFractionMap_trans G e.symm.toEmbedding e.toEmbedding).symm
    rw [he, groupPowerFractionMap_refl] at h
    exact DFunLike.congr_fun h (y : GroupPowerFraction G J)

@[simp] theorem partialCoordinateReindexEquiv_val (e : I ≃ J) (x : groupPowerPartialSubalgebra G I) :
    (partialCoordinateReindexEquiv G e x : GroupPowerFraction G J) =
      groupPowerFractionAlgHom G e.toEmbedding (x : GroupPowerFraction G I) := rfl

variable [OreSet (MonoidAlgebra ℚ G)⁰]

/-- The binary tensor equivalence for any two-element coordinate type. -/
def binaryFractionTensorEquivAlong (e : Fin 2 ≃ I) :
    (GroupAlgebraOreDivisionRing G ⊗[ℚ] GroupAlgebraOreDivisionRing G) ≃ₐ[ℚ]
      groupPowerPartialSubalgebra G I :=
  (binaryFractionTensorEquiv G).trans (partialCoordinateReindexEquiv G e)

@[simp] theorem binaryFractionTensorEquivAlong_tmul [DecidableEq I] (e : Fin 2 ≃ I)
    (x y : GroupAlgebraOreDivisionRing G) :
    (binaryFractionTensorEquivAlong G e (x ⊗ₜ[ℚ] y) : GroupPowerFraction G I) =
      groupPowerFractionPointAlgHom G (e 0) x * groupPowerFractionPointAlgHom G (e 1) y := by
  rw [binaryFractionTensorEquivAlong, AlgEquiv.trans_apply, partialCoordinateReindexEquiv_val,
    binaryFractionTensorEquiv_val, binaryFractionTensor_tmul, map_mul]
  change groupPowerFractionMap G e.toEmbedding (groupPowerFractionPointMap G (0 : Fin 2) x) *
      groupPowerFractionMap G e.toEmbedding (groupPowerFractionPointMap G (1 : Fin 2) y) = _
  rw [← RingHom.comp_apply, groupPowerFractionMap_pointMap,
    ← RingHom.comp_apply, groupPowerFractionMap_pointMap]
  rfl

end
end HZFormalization
