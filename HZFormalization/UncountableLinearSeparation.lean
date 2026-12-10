import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Countable

/-! # Separating two vectors from a countable subspace -/

namespace HZFormalization

variable {K V : Type*} [DivisionRing K] [Countable K] [AddCommGroup V] [Module K V]

/-- The span of a countable set over a countable division ring is countable. -/
theorem countable_submodule_span (S : Set V) (hS : S.Countable) :
    (Submodule.span K S : Set V).Countable := by
  letI : Countable S := hS.to_subtype
  have h : Set.range (Subtype.val : S → V) = S := Subtype.range_coe
  rw [← h]
  exact Countable.to_set (inferInstance : Countable (Submodule.span K (Set.range (Subtype.val : S → V))))

/-- Two vectors in an uncountable set admit independent prescribed values under a linear
map annihilating a countable subspace. This is the linear choice in Proposition 6.20. -/
theorem exists_linear_pair_of_uncountable (S : Set V) (hS : ¬ S.Countable)
    (P : Submodule K V) [Countable P] :
    ∃ x ∈ S, ∃ y ∈ S, ∃ ℓ : V →ₗ[K] K × K,
      (∀ v ∈ P, ℓ v = 0) ∧ ℓ x = (1, 0) ∧ ℓ y = (0, 1) := by
  have hP : (P : Set V).Countable := Countable.to_set (inferInstance : Countable P)
  have hx : ¬ S ⊆ (P : Set V) := fun h => hS (hP.mono h)
  obtain ⟨x, hxS, hxP⟩ := Set.not_subset.mp hx
  let Q := Submodule.span K (insert x (P : Set V))
  have hQ : (Q : Set V).Countable := countable_submodule_span _ (hP.insert x)
  have hy : ¬ S ⊆ (Q : Set V) := fun h => hS (hQ.mono h)
  obtain ⟨y, hyS, hyQ⟩ := Set.not_subset.mp hy
  obtain ⟨f, hf, hfx⟩ := (0 : P →ₗ[K] K × K).exists_extend_of_notMem hxP (1, 0)
  obtain ⟨ℓ, hℓ, hℓy⟩ := (f.comp Q.subtype).exists_extend_of_notMem hyQ (0, 1)
  have he (v : V) (hv : v ∈ Q) : ℓ v = f v := DFunLike.congr_fun hℓ ⟨v, hv⟩
  refine ⟨x, hxS, y, hyS, ℓ, fun v hv => ?_, ?_, hℓy⟩
  · exact (he v (Submodule.subset_span (Set.mem_insert_of_mem _ hv))).trans
      (DFunLike.congr_fun hf ⟨v, hv⟩)
  · exact (he x (Submodule.subset_span (Set.mem_insert _ _))).trans hfx

end HZFormalization
