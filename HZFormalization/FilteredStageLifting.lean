import HZFormalization.TwistedFiltration
import HZFormalization.ZetaTowerLift

/-! # Compatible depth lifts starting at a specified coefficient truncation -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {C : OreTowerStage.{u}} {A G E H U M : Type u}
  [Group A] [Group G] [Group E] [Group H] [AddCommGroup U] [AddCommGroup M]
  [Module (OreTowerGroupAlgebra C) U] [Module (OreTowerGroupAlgebra C) M]
  {aToC : A →* C.carrier} {η : G →* E} {ζ : G →* A}

local notation "S" => OreTowerGroupAlgebra C

/-- Uniform depth gains in successive truncations lift the given first-stage map into the complete module. -/
theorem exists_zetaLift_completeFilteredSteps
    (D : OreTowerDatum C aToC H U) (f : U →ₗ[S] M)
    (F : ℕ → Submodule S M) (hF : Antitone F) (δ : Ordinal.{v})
    (hbij : Function.Bijective (moduleFiltrationLimitUnit F hF))
    (hstep : ∀ (n : ℕ) (g : E →* D.Extension ((F n).mkQ.comp f)),
      IsZetaMap η ζ (D.extensionSigma ((F n).mkQ.comp f)) g →
      ∀ α : Ordinal.{v}, α ≠ 0 → HasLowerCentralDepth g α →
      ∃ l : E →* D.Extension ((F (n + 1)).mkQ.comp f),
        IsZetaMap η ζ (D.extensionSigma ((F (n + 1)).mkQ.comp f)) l ∧
          (TwistedFiltration.transition D f F hF (Nat.le_succ n)).comp l = g ∧
          HasLowerCentralDepth l (α + δ))
    (g : E →* D.Extension ((F 0).mkQ.comp f))
    (hg : IsZetaMap η ζ (D.extensionSigma ((F 0).mkQ.comp f)) g)
    (α : Ordinal.{v}) (hα : α ≠ 0) (hd : HasLowerCentralDepth g α) :
    ∃ l : E →* D.Extension f, IsZetaMap η ζ (D.extensionSigma f) l ∧
      (D.extensionMap f (F 0).mkQ).comp l = g ∧ HasLowerCentralDepth l (α + δ * Ordinal.omega0) := by
  let j (n : ℕ) := (F n).mkQ.comp f
  let σ (n : ℕ) := D.extensionSigma (j n)
  let t := TwistedFiltration.transition D f F hF
  let p (n : ℕ) := D.extensionMap f (F n).mkQ
  have hp (i j : ℕ) (h : i ≤ j) : (t h).comp (p j) = p i :=
    MonoidHom.ext fun x => TwistedExtension.ext (Submodule.factor_mk (hF h) x.coefficient) rfl
  let q := SequentialGroupLimit.assemble t p hp
  let e : D.Extension f ≃* SequentialGroupLimit.Limit t := MulEquiv.ofBijective q (by
    constructor
    · intro x y h
      have hc : moduleFiltrationLimitUnit F hF x.coefficient = moduleFiltrationLimitUnit F hF y.coefficient := by
        apply Subtype.ext
        funext n
        exact congrArg (fun z : SequentialGroupLimit.Limit t => (z.val n).coefficient) h
      exact TwistedExtension.ext (hbij.1 hc)
        (congrArg (fun z : SequentialGroupLimit.Limit t => (z.val 0).base) h)
    · intro y
      let c : moduleFiltrationLimit F hF :=
        ⟨fun n => (y.val n).coefficient, fun i j h => congrArg TwistedExtension.coefficient (y.property i j h)⟩
      obtain ⟨m, hm⟩ := hbij.2 c
      refine ⟨⟨m, (y.val 0).base⟩, Subtype.ext (funext ?_)⟩
      intro n
      apply TwistedExtension.ext
      · exact congrArg (fun z : moduleFiltrationLimit F hF => z.val n) hm
      · exact (congrArg TwistedExtension.base (y.property 0 n (Nat.zero_le n))).symm)
  have hσ : e.toMonoidHom.comp (D.extensionSigma f) =
      SequentialGroupLimit.assemble t σ (TwistedFiltration.transition_sigma D f F hF) := by
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    funext n
    exact TwistedExtension.ext (map_zero (F n).mkQ) rfl
  let β (n : ℕ) : Ordinal.{v} := α + δ * n
  have hβ₀ : HasLowerCentralDepth g (β 0) := by simpa only [β, Nat.cast_zero, mul_zero, add_zero] using hd
  have hβstep (n : ℕ) (x : E →* D.Extension (j n))
      (hx : IsZetaMap η ζ (σ n) x) (hdx : HasLowerCentralDepth x (β n)) :
      ∃ x' : E →* D.Extension (j (n + 1)), IsZetaMap η ζ (σ (n + 1)) x' ∧
        HasLowerCentralDepth x' (β (n + 1)) ∧ (t (Nat.le_succ n)).comp x' = x := by
    have hn : β n ≠ 0 := by simp [β, Ordinal.add_eq_zero_iff, hα]
    obtain ⟨x', hζ', hproj, hd'⟩ := hstep n x hx (β n) hn hdx
    refine ⟨x', hζ', ?_, hproj⟩
    simpa only [β, Nat.cast_succ, mul_add, mul_one, add_assoc] using hd'
  obtain ⟨l, hlζ, hld, hl₀⟩ := SequentialGroupLimit.exists_zetaLimit_lift t
    (TwistedFiltration.transition_id D f F hF) (TwistedFiltration.transition_comp D f F hF)
    σ (TwistedFiltration.transition_sigma D f F hF) β g hg hβ₀ hβstep
  have hsigma : e.symm.toMonoidHom.comp
      (SequentialGroupLimit.assemble t σ (TwistedFiltration.transition_sigma D f F hF)) =
      D.extensionSigma f := by
    apply MonoidHom.ext
    intro a
    have h := DFunLike.congr_fun hσ a
    change e.symm _ = _
    rw [← h]
    exact e.symm_apply_apply _
  refine ⟨e.symm.toMonoidHom.comp l, hlζ.postcomp _ hsigma, ?_, ?_⟩
  · have hcoord : (p 0).comp e.symm.toMonoidHom = SequentialGroupLimit.proj t 0 :=
      MonoidHom.ext fun x => congrArg (fun z => z.val 0) (e.apply_symm_apply x)
    change ((p 0).comp (e.symm.toMonoidHom.comp l)) = g
    rwa [← MonoidHom.comp_assoc, hcoord]
  · have h := hld.postcomp e.symm.toMonoidHom
    change HasLowerCentralDepth _ (⨆ n : ℕ, α + δ * n) at h
    have hsup : (⨆ n : ℕ, α + δ * n) = α + δ * Ordinal.omega0 := by
      rw [← (Ordinal.isNormal_add_right α).map_iSup (Ordinal.bddAbove_of_small (Set.range (fun n : ℕ => δ * n))),
        Ordinal.iSup_mul_natCast]
    rwa [hsup] at h

end
end HZFormalization
