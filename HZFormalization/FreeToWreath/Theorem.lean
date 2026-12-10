import HZFormalization.FreeToWreath.Induction
import HZFormalization.LocalizationUniverse

/-! # Theorem 1 and the reduction to an arbitrary group mapping onto the wreath product -/
namespace HZFormalization.FreeToWreath
open scoped Ordinal
noncomputable section

/-- The nonzero image detected by the first coordinate of the pair. -/
theorem exists_detected_element (k : ℕ) : ∃ p ∈ Q (k + 1), Lπ p ≠ 1 := by
  obtain ⟨ρ, _, _, p, h, hp, _, hρp, _⟩ := pair_detection k
  refine ⟨p, hp, ?_⟩
  intro hz
  rw [hz, map_one] at hρp
  have he := congrArg (fun x : OreDetectionPairGroup (rationalOreTower k) => x.left.toAdd.1) hρp
  exact zero_ne_one he

/-- Theorem 1 of the PDF, stated as nontriviality of the image subgroup. -/
theorem lowerCentral_image_ne_bot (α : Ordinal.{0}) (_hα : 1 ≤ α)
    (hαω : α < (ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) :
    (lowerCentral LF α).map Lπ ≠ ⊥ := by
  have hsup := Ordinal.apply_omega0_of_isNormal (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
  rw [← hsup] at hαω
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hαω
  obtain ⟨p, hp, hne⟩ := exists_detected_element k
  have hpow : (ω : Ordinal.{0}) ^ (k : Ordinal.{0}) ≤ (ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0}) :=
    Ordinal.opow_le_opow_right Ordinal.omega0_pos (by simp)
  have hm : p ∈ lowerCentral LF α :=
    lowerCentral_antitone LF (hk.le.trans hpow) ((iteratedResidual_bounds LF (k + 1)).1 hp)
  intro hz
  exact hne (Subgroup.mem_bot.mp (hz ▸ Subgroup.mem_map_of_mem Lπ hm))

/-- Proposition 1.2 with rho explicitly defined on the indicated quotient stage.
The zero-based index k represents level k+1 of the PDF. -/
theorem pair_detection_on_stage (k : ℕ) :
    let α := (ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0}) * 2
    ∃ ρ : LowerCentralQuotient LW α →* OreDetectionPairGroup (rationalOreTower k),
      ∃ p h : LF, p ∈ Q (k + 1) ∧ h ∈ Q (k + 1) ∧
        ρ (QuotientGroup.mk (Lπ p)) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) ∧
        ρ (QuotientGroup.mk (Lπ h)) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) := by
  obtain ⟨ρ, _, hd, p, h, hp, hh, hρp, hρh⟩ := pair_detection k
  exact ⟨QuotientGroup.lift _ ρ hd, p, h, hp, hh, hρp, hρh⟩

universe u

/-- The reduction mentioned before Theorem 1: lift the two standard generators
through the epimorphism, localize, and use the commuting triangle.
There is no finite-generation assumption on G. -/
theorem length_lower_bound {G : Type u} [Group G]
    (π : G →* IntegralWreath) (hπ : Function.Surjective π) :
    (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≤ hzLength G := by
  obtain ⟨a, ha⟩ := hπ wreathShift
  obtain ⟨b, hb⟩ := hπ wreathLamp
  let f₀ : F →* G := FreeGroup.lift fun i : Fin 2 => if i = 1 then b else a
  have htriangle : π.comp f₀ = epimorphism := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [f₀, epimorphism, freeWreathMap, freeWreathGenerator, ha, hb]
  let Lf := localizationMapAcross f₀
  let Lπ' := localizationMapAcross π
  have hcomm : Lπ'.comp Lf = Lπ := by
    change (localizationMapAcross π).comp (localizationMapAcross f₀) = Lπ
    rw [← localizationMapAcross_comp, htriangle, localizationMapAcross_eq]
  have hQ (k : ℕ) : iteratedResidual (LocalizationGroup G) k ≠ ⊥ := by
    intro hz
    obtain ⟨p, hp, hne⟩ := exists_detected_element k
    have hm := iteratedResidual_map_le Lf (k + 1) (Subgroup.mem_map_of_mem Lf hp)
    have hzero : Lf p = 1 :=
      Subgroup.mem_bot.mp (hz ▸ iteratedResidual_succ_le k hm)
    apply hne
    have he := DFunLike.congr_fun hcomm p
    change Lπ' (Lf p) = Lπ p at he
    rw [hzero, map_one] at he
    exact he.symm
  exact omega_opow_omega_le_length_of_iteratedResidual_ne_bot (LocalizationGroup G)
    (localizationGroup_transfinitelyNilpotent G) hQ

end
end HZFormalization.FreeToWreath
