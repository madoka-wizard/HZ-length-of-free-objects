import HZFormalization.BalancedPresentationHZ
import HZFormalization.BalancedPresentationFactorization

/-! # Homological locality and balanced equations -/

universe u

namespace HZFormalization

variable {G H K : Type u} [Group G] [Group H] [Group K]

/-- A surjective HZ-map has the unique extension property against transfinitely
nilpotent targets. -/
theorem IsHZMap.precomp_bijective_of_surjective {f : G →* H} (hf : IsHZMap f)
    (hs : Function.Surjective f) (hK : TransfinitelyNilpotent K) :
    Function.Bijective (fun a : H →* K => a.comp f) := by
  refine ⟨fun a b h => MonoidHom.ext fun y => ?_, fun a => ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    exact DFunLike.congr_fun h x
  · obtain ⟨α, _, hα⟩ := hK
    have hfixed := (isHZMap_iff_ker_commutator_eq f hs).mp hf
    have hle : f.ker ≤ a.ker := by
      intro x hx
      have hm : a x ∈ lowerCentral K α :=
        lowerCentral_map_le a α ⟨x, le_lowerCentral_of_commutator_eq f.ker hfixed α hx, rfl⟩
      rw [hα] at hm
      exact Subgroup.mem_bot.mp hm
    let e := QuotientGroup.quotientKerEquivOfSurjective f hs
    let b := (QuotientGroup.lift f.ker a hle).comp e.symm.toMonoidHom
    refine ⟨b, MonoidHom.ext fun x => ?_⟩
    change QuotientGroup.lift f.ker a hle (e.symm (e (QuotientGroup.mk x))) = a x
    rw [e.symm_apply_apply]
    rfl

/-- The unique extension property across balanced presentations solves balanced systems. -/
theorem IsHZLocal.hasUniqueBalancedSolutions (hK : IsHZLocal K) :
    HasUniqueBalancedSolutions.{u, u} K := by
  intro J S
  let P := BalancedPresentation.Adjoined S
  let η := BalancedPresentation.unit S
  have hη := hK η (BalancedPresentation.isHZMap_unit S)
  obtain ⟨a, ha⟩ := hη.2 (MonoidHom.id K)
  have hx := (BalancedPresentation.variableValue_isSolution S).mapCoefficients a
  have hcoef : (a : P → K) ∘ η = id := funext (DFunLike.congr_fun ha)
  have hx' : S.IsSolution (a ∘ BalancedPresentation.variableValue S) := by
    rwa [BalancedSystem.mapCoefficients_comp, hcoef, BalancedSystem.mapCoefficients_id] at hx
  refine ⟨_, hx', fun y hy => ?_⟩
  have hym : (S.mapCoefficients (MonoidHom.id K)).IsSolution y := by
    change (S.mapCoefficients id).IsSolution y
    rwa [BalancedSystem.mapCoefficients_id]
  let b := BalancedPresentation.lift S (MonoidHom.id K) y hym
  have hb : b.comp η = MonoidHom.id K :=
    MonoidHom.ext fun x => BalancedPresentation.lift_unit S (MonoidHom.id K) y hym x
  have hba : b = a := hη.1 (hb.trans ha.symm)
  funext j
  change y j = a (BalancedPresentation.variableValue S j)
  rw [← hba]
  exact (BalancedPresentation.lift_variableValue S (MonoidHom.id K) y hym j).symm

/-- An HZ-map factors into a balanced presentation followed by a surjective HZ-map. -/
theorem IsHZMap.exists_balanced_factorization {f : G →* H} (hf : IsHZMap f) :
    ∃ S : BalancedSystem G H, ∃ p : BalancedPresentation.Adjoined S →* H,
      IsHZMap p ∧ Function.Surjective p ∧ p.comp (BalancedPresentation.unit S) = f := by
  obtain ⟨S, p, hp, heq⟩ := BalancedPresentation.exists_surjective_factorization f
    ((isHZMap_iff_abelianization f).mp hf).1.2
  exact ⟨S, p, IsHZMap.of_comp (heq ▸ hf) (BalancedPresentation.isHZMap_unit S), hp, heq⟩

/-- Unique solvability gives unique extension across any HZ-map. -/
theorem HasUniqueBalancedSolutions.isHZLocal (hK : HasUniqueBalancedSolutions.{u, u} K) :
    IsHZLocal K := by
  have hnil := transfinitelyNilpotent_of_hasUniqueBalancedSolutions hK
  intro G H _ _ f hf
  obtain ⟨S, p, hp, hsurj, heq⟩ := hf.exists_balanced_factorization
  have h₁ := BalancedPresentation.hom_restrict_bijective S hK
  have h₂ := hp.precomp_bijective_of_surjective hsurj hnil
  have hcomp := h₁.comp h₂
  simpa only [Function.comp_def, MonoidHom.comp_assoc, heq] using hcomp

/-- Theorem 2.4, in the group and variable universe of the homological test maps. -/
theorem isHZLocal_iff_hasUniqueBalancedSolutions :
    IsHZLocal K ↔ HasUniqueBalancedSolutions.{u, u} K :=
  ⟨IsHZLocal.hasUniqueBalancedSolutions, HasUniqueBalancedSolutions.isHZLocal⟩

end HZFormalization
