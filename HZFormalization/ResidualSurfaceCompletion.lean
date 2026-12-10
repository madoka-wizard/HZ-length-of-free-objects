import HZFormalization.CompletionSurfaceLifts
import HZFormalization.IteratedResidualLocality
import HZFormalization.LocalizationConstruction

/-! # Surface witnesses in the iterated residual series -/

namespace HZFormalization

/-- Extend the two free generators into the local residual subgroup. If a target map
kills the next residual subgroup, its composite factors through the completed free group,
and surface relations in that completion lift modulo the next residual subgroup. -/
theorem exists_residual_surface_completion {E T : Type} [Group E] [Group T]
    (hE : IsHZLocal E) (k : ℕ) (ρ : E →* T)
    (hkill : iteratedResidual E (k + 1) ≤ ρ.ker) (c d : iteratedResidual E k) :
    ∃ ν : Completion SurfaceFreeGroup →* T,
      ν (completionUnit SurfaceFreeGroup surfaceFreeX) = ρ c ∧
      ν (completionUnit SurfaceFreeGroup surfaceFreeY) = ρ d ∧
      ∀ r s : Completion SurfaceFreeGroup,
        inverseFirstCommutator r (completionUnit SurfaceFreeGroup surfaceFreeX) *
          inverseFirstCommutator s (completionUnit SurfaceFreeGroup surfaceFreeY) = 1 →
        ∃ r' s' : iteratedResidual E k, ρ r' = ν r ∧ ρ s' = ν s ∧
          inverseFirstCommutator (r' : E) c * inverseFirstCommutator (s' : E) d ∈
            iteratedResidual E (k + 1) := by
  let Q := iteratedResidual E k
  let η := localizationUnit SurfaceFreeGroup
  let hη := localizationUnit_isHZLocalization SurfaceFreeGroup
  let f : SurfaceFreeGroup →* Q := FreeGroup.lift fun i : Fin 2 => if i = 1 then c else d
  let ψ := hη.lift (hE.iteratedResidual k) f
  have hc : ψ (η surfaceFreeX) = c := by
    have h := DFunLike.congr_fun (hη.lift_comp (hE.iteratedResidual k) f) surfaceFreeX
    change ψ (η surfaceFreeX) = f surfaceFreeX at h
    rw [h]
    simp [f, surfaceFreeX]
  have hd : ψ (η surfaceFreeY) = d := by
    have h := DFunLike.congr_fun (hη.lift_comp (hE.iteratedResidual k) f) surfaceFreeY
    change ψ (η surfaceFreeY) = f surfaceFreeY at h
    rw [h]
    simp [f, surfaceFreeY]
  let θ := ρ.comp (Q.subtype.comp ψ)
  have hθ : hη.toCompletion.ker ≤ θ.ker := by
    rw [hη.toCompletion_ker]
    intro x hx
    exact hkill ((mem_iteratedResidual_succ_iff k (ψ x)).2 (lowerCentral_mem_map ψ hx))
  have hsurj := hη.toCompletion_surjective_of_abelianization
    (completionUnit_abelianization_surjective SurfaceFreeGroup)
  let ν := hη.toCompletion.liftOfSurjective hsurj ⟨θ, hθ⟩
  have hν (x : LocalizationGroup SurfaceFreeGroup) : ν (hη.toCompletion x) = ρ (ψ x) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hηx := DFunLike.congr_fun hη.toCompletion_comp surfaceFreeX
  have hηy := DFunLike.congr_fun hη.toCompletion_comp surfaceFreeY
  change hη.toCompletion (η surfaceFreeX) = completionUnit SurfaceFreeGroup surfaceFreeX at hηx
  change hη.toCompletion (η surfaceFreeY) = completionUnit SurfaceFreeGroup surfaceFreeY at hηy
  refine ⟨ν, by rw [← hηx, hν, hc], by rw [← hηy, hν, hd], ?_⟩
  intro r s hrel
  obtain ⟨r', hr⟩ := hsurj r
  obtain ⟨s', hs⟩ := hsurj s
  refine ⟨ψ r', ψ s', (hν r').symm.trans (congrArg ν hr),
    (hν s').symm.trans (congrArg ν hs), ?_⟩
  have hω : inverseFirstCommutator r' (η surfaceFreeX) *
      inverseFirstCommutator s' (η surfaceFreeY) ∈
        lowerCentral (LocalizationGroup SurfaceFreeGroup) Ordinal.omega0 := by
    rw [← hη.toCompletion_ker, MonoidHom.mem_ker]
    simpa only [inverseFirstCommutator, map_mul, map_inv, hr, hs, hηx, hηy] using hrel
  have hψ := lowerCentral_mem_map ψ hω
  simpa only [inverseFirstCommutator, map_mul, map_inv, hc, hd, Subgroup.coe_mul, Subgroup.coe_inv]
    using (mem_iteratedResidual_succ_iff k _).2 hψ

end HZFormalization
