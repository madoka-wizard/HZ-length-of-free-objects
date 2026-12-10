import HZFormalization.HopfFormula
import HZFormalization.TransgressionNaturality

/-! # A free-relator criterion for surjectivity on second integral homology -/

namespace HZFormalization

noncomputable section

universe u v

/-- The canonical free presentation on the underlying elements of a group. -/
def freeEvaluation (G : Type u) [Group G] : FreeGroup G →* G := FreeGroup.lift id

theorem freeEvaluation_surjective (G : Type u) [Group G] : Function.Surjective (freeEvaluation G) :=
  fun g => ⟨FreeGroup.of g, by simp [freeEvaluation]⟩

variable {G H : Type u} [Group G] [Group H]

private theorem freeEvaluation_square (f : G →* H) :
    (freeEvaluation H).comp (FreeGroup.map f) = f.comp (freeEvaluation G) := by
  apply FreeGroup.ext_hom
  intro g
  simp [freeEvaluation]

private def relatorClass (K : Type u) [Group K] (r : HopfIntersection (freeEvaluation K)) :
    IntegralHomology K 2 :=
  (hopfFormula (freeEvaluation K) (freeEvaluation_surjective K)).symm
    (Additive.ofMul (QuotientGroup.mk' _ r))

private theorem relatorClass_surjective (K : Type u) [Group K] : Function.Surjective (relatorClass K) :=
  (hopfFormula (freeEvaluation K) (freeEvaluation_surjective K)).symm.surjective.comp
    (QuotientGroup.mk'_surjective _)

private theorem relatorClass_transgression (K : Type u) [Group K] (r : HopfIntersection (freeEvaluation K)) :
    integralTransgression (freeEvaluation K) (freeEvaluation_surjective K) (relatorClass K r) =
      Additive.ofMul (RelativeAbelianization.of (freeEvaluation K).ker r.val) :=
  integralTransgression_hopfFormula_symm_mk (freeEvaluation K) (freeEvaluation_surjective K) r

/-- Each target relator in the commutator subgroup lifts modulo commutators with the relation subgroup. -/
def HasHopfRelatorLifts (f : G →* H) : Prop :=
  ∀ r : FreeGroup H, freeEvaluation H r = 1 → r ∈ commutator (FreeGroup H) →
    ∃ s : FreeGroup G, freeEvaluation G s = 1 ∧ s ∈ commutator (FreeGroup G) ∧
      FreeGroup.map f s * r⁻¹ ∈ ⁅(freeEvaluation H).ker, (⊤ : Subgroup (FreeGroup H))⁆

private theorem relatorClass_map_criterion (f : G →* H)
    (s : HopfIntersection (freeEvaluation G)) (r : HopfIntersection (freeEvaluation H)) :
    integralHomologyMap f 2 (relatorClass G s) = relatorClass H r ↔
      FreeGroup.map f s.val.val * r.val.val⁻¹ ∈ ⁅(freeEvaluation H).ker, (⊤ : Subgroup (FreeGroup H))⁆ := by
  let q := freeEvaluation G
  let p := freeEvaluation H
  let a := FreeGroup.map f
  let ht := ker_le_comap_of_square q p a f (freeEvaluation_square f)
  let τ := integralTransgression p (freeEvaluation_surjective H)
  rw [← (integralTransgression_injective_of_free_presentation p (freeEvaluation_surjective H)).eq_iff]
  rw [integralTransgression_natural q p a f (freeEvaluation_square f) (freeEvaluation_surjective G)
    (freeEvaluation_surjective H), relatorClass_transgression, relatorClass_transgression]
  change RelativeAbelianization.map a ht (RelativeAbelianization.of q.ker s.val) =
    RelativeAbelianization.of p.ker r.val ↔ _
  rw [RelativeAbelianization.map_of]
  exact QuotientGroup.eq_iff_div_mem.trans (by rfl)

/-- The canonical presentations express the degree-two condition without referring to a coefficient universe. -/
theorem integralHomologyMap_two_surjective_iff_hopfRelatorLifts (f : G →* H) :
    Function.Surjective (integralHomologyMap f 2) ↔ HasHopfRelatorLifts f := by
  constructor
  · intro hf r hr hcomm
    let r' : HopfIntersection (freeEvaluation H) := ⟨⟨r, hr⟩, hcomm⟩
    obtain ⟨y, hy⟩ := hf (relatorClass H r')
    obtain ⟨s, rfl⟩ := relatorClass_surjective G y
    exact ⟨s.val.val, s.val.property, s.property, (relatorClass_map_criterion f s r').mp hy⟩
  · intro hf y
    obtain ⟨r, rfl⟩ := relatorClass_surjective H y
    obtain ⟨s, hs, hcomm, hrel⟩ := hf r.val.val r.val.property r.property
    let s' : HopfIntersection (freeEvaluation G) := ⟨⟨s, hs⟩, hcomm⟩
    exact ⟨relatorClass G s', (relatorClass_map_criterion f s' r).mpr hrel⟩

end
end HZFormalization
