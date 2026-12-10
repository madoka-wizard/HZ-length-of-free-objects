import HZFormalization.BalancedLocality
import HZFormalization.LocalCompletion

/-! # Surjectivity of localization extensions from abelianization -/

universe u

namespace HZFormalization

variable {G L K : Type u} [Group G] [Group L] [Group K]

/-- The extension to a local target is surjective if the original homomorphism
is surjective on abelianization. -/
theorem IsHZLocalization.lift_surjective_of_abelianization {η : G →* L} (hη : IsHZLocalization η)
    (hK : IsHZLocal K) (f : G →* K) (hf : Function.Surjective (Abelianization.map f)) :
    Function.Surjective (hη.lift hK f) := by
  obtain ⟨S, p, hp, hcomp⟩ := BalancedPresentation.exists_surjective_factorization f hf
  let i := BalancedPresentation.unit S
  have hi := BalancedPresentation.isHZMap_unit S
  obtain ⟨a, ha⟩ := (hη.localTarget i hi).2 η
  change a.comp i = η at ha
  have he : (hη.lift hK f).comp a = p := by
    apply (hK i hi).1
    change ((hη.lift hK f).comp a).comp i = p.comp i
    rw [MonoidHom.comp_assoc, ha, hη.lift_comp, hcomp]
  rw [← he] at hp
  exact Function.Surjective.of_comp hp

theorem IsHZLocalization.toCompletion_surjective_of_abelianization {η : G →* L} (hη : IsHZLocalization η)
    (hf : Function.Surjective (Abelianization.map (completionUnit G))) :
    Function.Surjective hη.toCompletion :=
  hη.lift_surjective_of_abelianization (isHZLocal_completion G) _ hf

theorem IsHZLocalization.omegaStageToCompletion_surjective_of_abelianization {η : G →* L}
    (hη : IsHZLocalization η) (hf : Function.Surjective (Abelianization.map (completionUnit G))) :
    Function.Surjective hη.omegaStageToCompletion := by
  intro c
  obtain ⟨x, hx⟩ := hη.toCompletion_surjective_of_abelianization hf c
  exact ⟨QuotientGroup.mk x, hx⟩

end HZFormalization
