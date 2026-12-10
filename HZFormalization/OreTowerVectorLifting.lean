import HZFormalization.OreTowerDatum
import HZFormalization.OreInjective
import HZFormalization.ZetaDepth
import Mathlib.Algebra.Module.Projective

/-! # Lifting properties for the data at a tower stage -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{u})

/-- The scalar action of the rational group algebra on a fraction vector space. -/
@[implicit_reducible]
def fractionScalarModule (I : Type*) [AddCommGroup I] [Module C.Fraction I] :
    Module (OreTowerGroupAlgebra C) I :=
  Module.compHom I (oreFractionNumerator (OreTowerGroupAlgebra C))

attribute [local instance] fractionScalarModule

/-- A module with a countable spanning set. -/
def CountablyGeneratedModule (R X : Type*) [Ring R] [AddCommGroup X] [Module R X] : Prop :=
  ∃ s : Set X, s.Countable ∧ Submodule.span R s = ⊤

variable {A G E : Type u} [Group A] [Group G] [Group E]
variable (aToC : A →* C.carrier) (η : G →* E) (ζ : G →* A)

local notation "S" => OreTowerGroupAlgebra C

/-- The lifting clause of Proposition 6.14, relative to a chosen coefficient map. -/
def OreTowerModuleLiftProperty {U M : Type u} [AddCommGroup U] [AddCommGroup M] [Module S U] [Module S M]
    (j : U →ₗ[S] M) (δ : Ordinal.{v}) : Prop :=
  ∀ (H : Type u) [Group H] (D : OreTowerDatum C aToC H U) (f : E →* H),
    IsZetaMap η ζ D.sigma f → ∀ α : Ordinal.{v}, α ≠ 0 → HasLowerCentralDepth f α →
    ∃ l : E →* D.Extension j,
      IsZetaMap η ζ (D.extensionSigma j) l ∧ (D.extensionProjection j).comp l = f ∧
        HasLowerCentralDepth l (α + δ)

/-- The statement of Corollary 6.15 with its ordinal depth increment as a parameter. -/
def OreTowerVectorLiftProperty (δ : Ordinal.{v}) : Prop :=
  ∀ (U : Type u) [AddCommGroup U] [Module S U], Module.Projective S U → CountablyGeneratedModule S U →
    ∀ (I : Type u) [AddCommGroup I] [Module C.Fraction I],
      ∀ l : U →ₗ[S] I, OreTowerModuleLiftProperty C aToC η ζ l δ

variable {C aToC η ζ}

theorem OreTowerModuleLiftProperty.postcomp {U M I : Type u} [AddCommGroup U] [AddCommGroup M] [AddCommGroup I]
    [Module S U] [Module S M] [Module S I] {j : U →ₗ[S] M} {δ : Ordinal.{v}}
    (h : OreTowerModuleLiftProperty C aToC η ζ j δ) (e : M →ₗ[S] I) :
    OreTowerModuleLiftProperty C aToC η ζ (e.comp j) δ := by
  intro H _ D f hf α hα hd
  obtain ⟨l, hζ, hl, hdepth⟩ := h H D f hf α hα hd
  refine ⟨(D.extensionMap j e).comp l, hζ.postcomp _ (D.extensionMap_comp_sigma j e), ?_, hdepth.postcomp _⟩
  rw [← MonoidHom.comp_assoc, D.extensionProjection_comp_map, hl]

/-- The injectivity from Lemma 6.7 converts a projective module cover into the lifting of Corollary 6.15. -/
theorem oreTowerVectorLiftProperty_of_moduleCovers (δ : Ordinal.{v})
    (hcovers : ∀ (U : Type u) [AddCommGroup U] [Module S U], Module.Projective S U →
      CountablyGeneratedModule S U →
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module S M), ∃ j : U →ₗ[S] M,
        Function.Injective j ∧ OreTowerModuleLiftProperty C aToC η ζ j δ) :
    OreTowerVectorLiftProperty C aToC η ζ δ := by
  intro U _ _ hproj hcg I _ _ l
  obtain ⟨M, hM, hmod, j, hj, hlift⟩ := hcovers U hproj hcg
  letI : AddCommGroup M := hM
  letI : Module S M := hmod
  have hI : Module.Injective S I := injective_restrictScalars_of_ore (oreFractionNumerator S)
    (oreFractionNumerator_injective (R := S))
  obtain ⟨e, he⟩ := hI.out j hj l
  have heq : e.comp j = l := LinearMap.ext he
  rw [← heq]
  exact hlift.postcomp e

end
end HZFormalization
