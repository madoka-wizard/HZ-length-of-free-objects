import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Kernels of the maps of free modules induced by surjections

The map between bar chains induced by a surjective group homomorphism is a
map of free modules on the tuples of group elements. Its kernel is generated
by differences of basis vectors in a common fiber.
-/

namespace HZFormalization

open Finsupp

theorem ker_lmapDomain_eq_span_fiberDifferences {R A B : Type*} [Ring R]
    (f : A → B) (hf : Function.Surjective f) :
    LinearMap.ker (lmapDomain R R f) = Submodule.span R
      {z | ∃ a b, f a = f b ∧ z = single a (1 : R) - single b 1} := by
  let S := Submodule.span R {z | ∃ a b, f a = f b ∧ z = single a (1 : R) - single b 1}
  let s := Function.surjInv hf
  have hs := Function.rightInverse_surjInv hf
  let d : (A →₀ R) →ₗ[R] (A →₀ R) := LinearMap.id -
    (lmapDomain R R s).comp (lmapDomain R R f)
  have hd (z : A →₀ R) : d z ∈ S := by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact S.zero_mem
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | single a r =>
      rw [← Finsupp.smul_single_one, map_smul]
      apply S.smul_mem
      apply Submodule.subset_span
      refine ⟨a, s (f a), (hs (f a)).symm, ?_⟩
      simp [d]
  apply le_antisymm
  · intro z hz
    change lmapDomain R R f z = 0 at hz
    have hdz : d z = z := by
      change z - lmapDomain R R s (lmapDomain R R f z) = z
      rw [hz, map_zero, sub_zero]
    simpa only [hdz] using hd z
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, b, hab, rfl⟩
    change lmapDomain R R f (single a 1 - single b 1) = 0
    rw [map_sub]
    simp [hab]

end HZFormalization
