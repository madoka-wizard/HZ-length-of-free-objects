import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Linear separation over a countable field -/

namespace HZFormalization

variable {K E : Type*} [Field K] [Countable K] [Field E] [Algebra K E]

/-- There are only countably many (f) for which (f) is a scalar or (fF) lies in the
span of (1,f), provided (F) is outside the scalar field. -/
theorem countable_bad_scalar_products (F : E) (hF : F ∉ Set.range (algebraMap K E)) :
    {f : E | f ∈ Submodule.span K ({1} : Set E) ∨
      f * F ∈ Submodule.span K ({1, f} : Set E)}.Countable := by
  apply ((Set.countable_range (algebraMap K E)).union
    (Set.countable_range fun ab : K × K => algebraMap K E ab.1 / (F - algebraMap K E ab.2))).mono
  rintro f (hf | hf)
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hf
    exact Or.inl ⟨a, by simpa only [Algebra.smul_def, mul_one] using ha⟩
  · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hf
    have hne : F - algebraMap K E b ≠ 0 :=
      sub_ne_zero.mpr fun h => hF ⟨b, h.symm⟩
    refine Or.inr ⟨(a, b), ((eq_div_iff hne).mpr ?_).symm⟩
    simp only [Algebra.smul_def, mul_one] at hab
    calc
      f * (F - algebraMap K E b) = f * F - algebraMap K E b * f := by
        rw [mul_sub, mul_comm f (algebraMap K E b)]
      _ = algebraMap K E a := by rw [← hab, add_sub_cancel_right]

/-- From two uncountable sets one can choose (F,f) and a linear form taking
prescribed values on (1,f,fF). This is the choice argument in Lemma 6.21. -/
theorem exists_scalar_product_separation (S T : Set E) (hS : ¬ S.Countable) (hT : ¬ T.Countable)
    (u v w : K) : ∃ F ∈ S, ∃ f ∈ T, ∃ μ : E →ₗ[K] K,
      μ 1 = u ∧ μ f = v ∧ μ (f * F) = w := by
  have hS' : ¬ S ⊆ Set.range (algebraMap K E) := fun h => hS ((Set.countable_range _).mono h)
  obtain ⟨F, hFS, hF⟩ := Set.not_subset.mp hS'
  have hT' : ¬ T ⊆ {f : E | f ∈ Submodule.span K ({1} : Set E) ∨
      f * F ∈ Submodule.span K ({1, f} : Set E)} :=
    fun h => hT ((countable_bad_scalar_products F hF).mono h)
  obtain ⟨f, hfT, hf⟩ := Set.not_subset.mp hT'
  have h₁ : f ∉ Submodule.span K ({1} : Set E) := fun h => hf (Or.inl h)
  have h₂ : f * F ∉ Submodule.span K ({1, f} : Set E) := fun h => hf (Or.inr h)
  have hone : (1 : E) ∉ (⊥ : Submodule K E) := by simp
  obtain ⟨l, _, hl⟩ := (0 : (⊥ : Submodule K E) →ₗ[K] K).exists_extend_of_notMem hone u
  let P := Submodule.span K ({1} : Set E)
  let hP : (1 : E) ∈ P := Submodule.mem_span_singleton_self 1
  obtain ⟨m, hm, hmf⟩ := (l.comp P.subtype).exists_extend_of_notMem h₁ v
  have hm₁ : m 1 = u := (DFunLike.congr_fun hm ⟨1, hP⟩).trans hl
  let Q := Submodule.span K ({1, f} : Set E)
  obtain ⟨μ, hμ, hμfF⟩ := (m.comp Q.subtype).exists_extend_of_notMem h₂ w
  have hQ₁ : (1 : E) ∈ Q := Submodule.subset_span (by simp)
  have hQf : f ∈ Q := Submodule.subset_span (by simp)
  exact ⟨F, hFS, f, hfT, μ, (DFunLike.congr_fun hμ ⟨1, hQ₁⟩).trans hm₁,
    (DFunLike.congr_fun hμ ⟨f, hQf⟩).trans hmf, hμfF⟩

end HZFormalization
