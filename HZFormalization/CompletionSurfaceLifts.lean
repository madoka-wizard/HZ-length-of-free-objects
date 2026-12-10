import HZFormalization.FinitelyGeneratedCompletion
import HZFormalization.SurfaceFamily

/-! # Lifting surface relations from a completion to a localization -/

namespace HZFormalization

/-- Surface witnesses in the completion lift to the localization of a finitely generated
group, with their commutator product in the first infinite lower central subgroup.
The shift is lifted by the original localization unit. -/
theorem IsHZLocalization.exists_lifted_surface_witnesses {G L : Type} [Group G] [Group L]
    [Group.FG G] {η : G →* L} (hη : IsHZLocalization η)
    (a : G) (p r s : Completion G)
    (hrel : inverseFirstCommutator r p * inverseFirstCommutator s (completionUnit G a) = 1) :
    ∃ p' r' s' : L, hη.toCompletion p' = p ∧ hη.toCompletion r' = r ∧ hη.toCompletion s' = s ∧
      inverseFirstCommutator r' p' * inverseFirstCommutator s' (η a) ∈
        lowerCentral L Ordinal.omega0.{0} := by
  have hs := hη.toCompletion_surjective_of_abelianization (completionUnit_abelianization_surjective G)
  obtain ⟨p', hp⟩ := hs p
  obtain ⟨r', hr⟩ := hs r
  obtain ⟨s', hs'⟩ := hs s
  refine ⟨p', r', s', hp, hr, hs', ?_⟩
  rw [← hη.toCompletion_ker, MonoidHom.mem_ker]
  have ha := DFunLike.congr_fun hη.toCompletion_comp a
  change hη.toCompletion (η a) = completionUnit G a at ha
  simpa only [inverseFirstCommutator, map_mul, map_inv, hp, hr, hs', ha] using hrel

end HZFormalization
