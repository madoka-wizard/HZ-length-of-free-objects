import HZFormalization.OreSuccessorFactorSet
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Lifting across one successor coefficient layer -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet fractionScalarModule successorIntersectionModule

variable (C : OreTowerStage.{u}) {A G E H U M : Type u}
  [Group A] [Group G] [Group E] [Group H] [AddCommGroup U] [AddCommGroup M]

local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor

variable [Module (OreTowerGroupAlgebra C.successor) U] [Module (OreTowerGroupAlgebra C.successor) M]
variable {aToC : A →* C.carrier} {η : G →* E} {ζ : G →* A}

/-- Lemma 6.16, with the depth gain supplied by the predecessor-stage vector lifting theorem. -/
theorem exists_zetaLift_successor_factor (δ : Ordinal.{v})
    (hprev : OreTowerVectorLiftProperty C aToC η ζ δ)
    (D : OreTowerDatum C.successor (C.successorInclusion.comp aToC) H U) (f : U →ₗ[T] M)
    (L K : Submodule T M) [Module C.Fraction K]
    (hact : SuccessorKernelActionFactors C K) (hsum : L ⊔ K = ⊤) (hf : f.range ≤ L)
    (hprojective : Module.Projective S (L ⊓ K : Submodule T M))
    (hcountable : CountablyGeneratedModule S (L ⊓ K : Submodule T M))
    (g : E →* D.Extension (K.mkQ.comp f))
    (hζ : IsZetaMap η ζ (D.extensionSigma (K.mkQ.comp f)) g)
    (α : Ordinal.{v}) (hα : α ≠ 0) (hd : HasLowerCentralDepth g α) :
    ∃ l : E →* D.Extension f, IsZetaMap η ζ (D.extensionSigma f) l ∧
      (D.extensionMap f K.mkQ).comp l = g ∧ HasLowerCentralDepth l (α + δ) := by
  let D₀ := successorFactorDatum C L K hact D f hsum hf
  let i := successorIntersectionToKernel C L K hact
  have h : OreTowerModuleLiftProperty C aToC η ζ i δ := hprev _ hprojective hcountable _ i
  obtain ⟨l, hζl, hl, hdl⟩ := h _ D₀ g hζ α hα hd
  let e := (successorFactorComparison C L K hact D f hsum hf).toMonoidHom
  have he : e.comp (D₀.extensionSigma i) = D.extensionSigma f :=
    successorFactorComparison_sigma C L K hact D f hsum hf
  refine ⟨e.comp l, hζl.postcomp e he, ?_, hdl.postcomp e⟩
  rw [← MonoidHom.comp_assoc]
  have hcmp : (D.extensionMap f K.mkQ).comp e = D₀.extensionProjection i :=
    successorFactorComparison_over C L K hact D f hsum hf
  rw [hcmp, hl]

/-- The same one-layer lift for any surjective coefficient transition, with its actual target. -/
theorem exists_zetaLift_successor_surjective {N : Type u} [AddCommGroup N]
    [Module (OreTowerGroupAlgebra C.successor) N] (δ : Ordinal.{v})
    (hprev : OreTowerVectorLiftProperty C aToC η ζ δ)
    (D : OreTowerDatum C.successor (C.successorInclusion.comp aToC) H U) (f : U →ₗ[T] M)
    (e : M →ₗ[T] N) (he : Function.Surjective e) (j : U →ₗ[T] N) (hj : e.comp f = j)
    (L : Submodule T M) [Module C.Fraction e.ker]
    (hact : SuccessorKernelActionFactors C e.ker) (hsum : L ⊔ e.ker = ⊤) (hf : f.range ≤ L)
    (hprojective : Module.Projective S (L ⊓ e.ker : Submodule T M))
    (hcountable : CountablyGeneratedModule S (L ⊓ e.ker : Submodule T M))
    (t : D.Extension f →* D.Extension j)
    (ht : ∀ x, t x = ⟨e x.coefficient, x.base⟩)
    (g : E →* D.Extension j) (hζ : IsZetaMap η ζ (D.extensionSigma j) g)
    (α : Ordinal.{v}) (hα : α ≠ 0) (hd : HasLowerCentralDepth g α) :
    ∃ l : E →* D.Extension f, IsZetaMap η ζ (D.extensionSigma f) l ∧
      t.comp l = g ∧ HasLowerCentralDepth l (α + δ) := by
  let j₀ := e.ker.mkQ.comp f
  let p := e.quotKerEquivOfSurjective he
  have hp (x : M) : p (e.ker.mkQ x) = e x := e.quotKerEquivOfSurjective_apply_mk he x
  let r : D.Extension j₀ →* D.Extension j := TwistedExtension.mapCoefficients
    p.toLinearMap.toAddMonoidHom (fun h m => D.coefficientAction_linear p.toLinearMap h m)
    (fun h k => (hp (f (D.cocycle.value h k))).trans (DFunLike.congr_fun hj (D.cocycle.value h k)))
  let r' : D.Extension j₀ ≃* D.Extension j := MulEquiv.ofBijective r ⟨
    fun x y h => TwistedExtension.ext (p.injective (congrArg (fun z : D.Extension j => z.coefficient) h))
      (congrArg (fun z : D.Extension j => z.base) h),
    fun y => ⟨⟨p.symm y.coefficient, y.base⟩,
      TwistedExtension.ext (p.apply_symm_apply _) rfl⟩⟩
  have hrσ : r'.toMonoidHom.comp (D.extensionSigma j₀) = D.extensionSigma j := by
    apply MonoidHom.ext
    intro a
    exact TwistedExtension.ext (map_zero p) rfl
  have hrσ' : r'.symm.toMonoidHom.comp (D.extensionSigma j) = D.extensionSigma j₀ := by
    apply MonoidHom.ext
    intro a
    apply r'.injective
    exact (r'.apply_symm_apply _).trans (DFunLike.congr_fun hrσ a).symm
  have ht' : t = r'.toMonoidHom.comp (D.extensionMap f e.ker.mkQ) := by
    apply MonoidHom.ext
    intro x
    rw [ht]
    exact TwistedExtension.ext (hp x.coefficient).symm rfl
  obtain ⟨l, hlζ, hlt, hld⟩ := exists_zetaLift_successor_factor C δ hprev D f L e.ker hact
    hsum hf hprojective hcountable (r'.symm.toMonoidHom.comp g)
    (hζ.postcomp _ hrσ') α hα (hd.postcomp _)
  refine ⟨l, hlζ, ?_, hld⟩
  rw [ht', MonoidHom.comp_assoc, hlt, ← MonoidHom.comp_assoc]
  exact MonoidHom.ext fun x => r'.apply_symm_apply (g x)

end
end HZFormalization
