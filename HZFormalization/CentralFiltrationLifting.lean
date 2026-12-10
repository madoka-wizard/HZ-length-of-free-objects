import HZFormalization.TwistedFiltration
import HZFormalization.OreTowerVectorLifting
import HZFormalization.ZetaTowerLift

/-! # Compatible central lifts into the completion of a filtered coefficient module -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {C : OreTowerStage.{u}} {A G E U M : Type u}
  [Group A] [Group G] [Group E] [AddCommGroup U] [AddCommGroup M]
  [Module (OreTowerGroupAlgebra C) U] [Module (OreTowerGroupAlgebra C) M]
  {aToC : A →* C.carrier} {η : G →* E} {ζ : G →* A}

/-- Iterated coefficient lifts gain the supremum of the finite multiples of their depth increment. -/
theorem oreTowerModuleLiftProperty_of_filteredSteps (δ : Ordinal.{v})
    (f : U →ₗ[OreTowerGroupAlgebra C] M) (F : ℕ → Submodule (OreTowerGroupAlgebra C) M)
    (hF : Antitone F) (hzero : F 0 = ⊤)
    (hstep : ∀ (H : Type u) [Group H] (D : OreTowerDatum C aToC H U) (n : ℕ)
      (g : E →* D.Extension ((F n).mkQ.comp f)),
      IsZetaMap η ζ (D.extensionSigma ((F n).mkQ.comp f)) g →
      ∀ α : Ordinal.{v}, α ≠ 0 → HasLowerCentralDepth g α →
      ∃ l : E →* D.Extension ((F (n + 1)).mkQ.comp f),
        IsZetaMap η ζ (D.extensionSigma ((F (n + 1)).mkQ.comp f)) l ∧
          (TwistedFiltration.transition D f F hF (Nat.le_succ n)).comp l = g ∧ HasLowerCentralDepth l (α + δ)) :
    OreTowerModuleLiftProperty C aToC η ζ (M := moduleFiltrationLimit F hF)
      (TwistedFiltration.completedCoefficient f F hF)
      (δ * (Ordinal.omega0 : Ordinal.{v})) := by
  intro H _ D g hg α hα hd
  let j (n : ℕ) := (F n).mkQ.comp f
  let σ (n : ℕ) := D.extensionSigma (j n)
  let t := TwistedFiltration.transition D f F hF
  let β (n : ℕ) : Ordinal.{v} := α + δ * n
  let seed : H →* D.Extension (j 0) := TwistedExtension.sectionHom (MonoidHom.id H) (fun a b => by
    change (F 0).mkQ (f (D.cocycle.value a b)) = 0
    apply (Submodule.Quotient.mk_eq_zero (F 0)).mpr
    rw [hzero]
    exact Submodule.mem_top)
  have hseed : seed.comp D.sigma = σ 0 := rfl
  have hseedProj : (D.extensionProjection (j 0)).comp seed = MonoidHom.id H := rfl
  have hβ₀ : HasLowerCentralDepth (seed.comp g) (β 0) := by
    simpa only [β, Nat.cast_zero, mul_zero, add_zero] using hd.postcomp seed
  have hβstep (n : ℕ) (x : E →* D.Extension (j n))
      (hx : IsZetaMap η ζ (σ n) x) (hdx : HasLowerCentralDepth x (β n)) :
      ∃ x' : E →* D.Extension (j (n + 1)), IsZetaMap η ζ (σ (n + 1)) x' ∧
        HasLowerCentralDepth x' (β (n + 1)) ∧ (t (Nat.le_succ n)).comp x' = x := by
    have hn : β n ≠ 0 := by simp [β, Ordinal.add_eq_zero_iff, hα]
    obtain ⟨x', hζ', hproj, hd'⟩ := hstep H D n x hx (β n) hn hdx
    refine ⟨x', hζ', ?_, hproj⟩
    simpa only [β, Nat.cast_succ, mul_add, mul_one, add_assoc] using hd'
  obtain ⟨l, hlζ, hld, hl₀⟩ := SequentialGroupLimit.exists_zetaLimit_lift t
    (TwistedFiltration.transition_id D f F hF) (TwistedFiltration.transition_comp D f F hF)
    σ (TwistedFiltration.transition_sigma D f F hF) β (seed.comp g) (hg.postcomp seed hseed) hβ₀ hβstep
  let e := TwistedFiltration.limitEquiv D f F hF
  have hsigma : e.symm.toMonoidHom.comp
      (SequentialGroupLimit.assemble t σ (TwistedFiltration.transition_sigma D f F hF)) =
      D.extensionSigma (M := moduleFiltrationLimit F hF) (TwistedFiltration.completedCoefficient f F hF) := by
    apply MonoidHom.ext
    intro a
    have h := DFunLike.congr_fun (TwistedFiltration.limitEquiv_comp_sigma D f F hF) a
    change e.symm _ = _
    rw [← h]
    exact e.symm_apply_apply _
  refine ⟨e.symm.toMonoidHom.comp l, hlζ.postcomp _ hsigma, ?_, ?_⟩
  · rw [← MonoidHom.comp_assoc, TwistedFiltration.projection_comp_limitEquiv_symm D f F hF 0,
      MonoidHom.comp_assoc, hl₀, ← MonoidHom.comp_assoc, hseedProj, MonoidHom.id_comp]
  · have h := hld.postcomp e.symm.toMonoidHom
    change HasLowerCentralDepth _ (⨆ n : ℕ, α + δ * n) at h
    have hsup : (⨆ n : ℕ, α + δ * n) = α + δ * Ordinal.omega0 := by
      rw [← (Ordinal.isNormal_add_right α).map_iSup (Ordinal.bddAbove_of_small (Set.range (fun n : ℕ => δ * n))),
        Ordinal.iSup_mul_natCast]
    rwa [hsup] at h

/-- Central successive coefficient kernels give the depth increase of `ω` in the base case of Proposition 6.14. -/
theorem oreTowerModuleLiftProperty_of_centralFiltration (hη : IsHZMap η)
    (f : U →ₗ[OreTowerGroupAlgebra C] M) (F : ℕ → Submodule (OreTowerGroupAlgebra C) M)
    (hF : Antitone F) (hzero : F 0 = ⊤)
    (hcentral : ∀ (n : ℕ) (b : C.carrier) (m : M), m ∈ F n →
      MonoidAlgebra.of ℚ C.carrier b • m - m ∈ F (n + 1)) :
    OreTowerModuleLiftProperty C aToC η ζ (M := moduleFiltrationLimit F hF)
      (TwistedFiltration.completedCoefficient f F hF) (Ordinal.omega0 : Ordinal.{v}) := by
  have h := oreTowerModuleLiftProperty_of_filteredSteps (aToC := aToC) (η := η) (ζ := ζ) 1 f F hF hzero (by
    intro H _ D n g hg α hα hd
    exact exists_zetaLift_of_central_kernel hη ζ (D.extensionSigma ((F (n + 1)).mkQ.comp f))
      (D.extensionSigma ((F n).mkQ.comp f)) (TwistedFiltration.transition D f F hF (Nat.le_succ n))
      (TwistedFiltration.transition_sigma D f F hF _ _ (Nat.le_succ n))
      (TwistedFiltration.transition_surjective D f F hF _ _ (Nat.le_succ n))
      (TwistedFiltration.transition_central D f F hF n (hcentral n)) g hg α hα hd)
  simpa only [one_mul] using h

/-- If the coefficient module is already its filtration limit, a lift into the limit is a lift into that module. -/
theorem oreTowerModuleLiftProperty_of_completeFiltration
    (f : U →ₗ[OreTowerGroupAlgebra C] M) (F : ℕ → Submodule (OreTowerGroupAlgebra C) M)
    (hF : Antitone F) (hbij : Function.Bijective (moduleFiltrationLimitUnit F hF)) (δ : Ordinal.{v})
    (h : OreTowerModuleLiftProperty C aToC η ζ (M := moduleFiltrationLimit F hF)
      (TwistedFiltration.completedCoefficient f F hF) δ) :
    OreTowerModuleLiftProperty C aToC η ζ f δ := by
  let e := LinearEquiv.ofBijective (moduleFiltrationLimitUnit F hF) hbij
  have hcomp : e.symm.toLinearMap.comp (TwistedFiltration.completedCoefficient f F hF) = f :=
    LinearMap.ext fun x => e.symm_apply_apply (f x)
  have h' := h.postcomp e.symm.toLinearMap
  rwa [hcomp] at h'

end
end HZFormalization

