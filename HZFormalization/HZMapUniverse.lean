import HZFormalization.UniversalFreeHopfCriterion

/-! # Transporting integral homology equivalences across universes -/

namespace HZFormalization

noncomputable section

universe u v

variable {G H : Type u} {G' H' : Type v} [Group G] [Group H] [Group G'] [Group H']

private theorem freeCongr_evaluation {X : Type u} {Y : Type v} [Group X] [Group Y] (e : X ≃* Y)
    (x : FreeGroup X) : freeEvaluation Y (FreeGroup.freeGroupCongr e.toEquiv x) = e (freeEvaluation X x) := by
  have h : (freeEvaluation Y).comp (FreeGroup.freeGroupCongr e.toEquiv).toMonoidHom =
      e.toMonoidHom.comp (freeEvaluation X) := by
    apply FreeGroup.ext_hom
    intro y
    simp [freeEvaluation]
  exact DFunLike.congr_fun h x

private theorem freeCongr_map_ker {X : Type u} {Y : Type v} [Group X] [Group Y] (e : X ≃* Y) :
    (freeEvaluation X).ker.map (FreeGroup.freeGroupCongr e.toEquiv).toMonoidHom = (freeEvaluation Y).ker := by
  let E := FreeGroup.freeGroupCongr e.toEquiv
  ext y
  rw [Subgroup.mem_map_equiv]
  change freeEvaluation X (E.symm y) = 1 ↔ freeEvaluation Y y = 1
  have hy := freeCongr_evaluation e (E.symm y)
  change freeEvaluation Y (E (E.symm y)) = e (freeEvaluation X (E.symm y)) at hy
  rw [E.apply_symm_apply] at hy
  rw [hy, ← map_one e, e.injective.eq_iff]

variable {f : G →* H} {f' : G' →* H'}
variable (eG : G ≃* G') (eH : H ≃* H') (h : f'.comp eG.toMonoidHom = eH.toMonoidHom.comp f)

include h in
private theorem freeCongr_natural (x : FreeGroup G) :
    FreeGroup.freeGroupCongr eH.toEquiv (FreeGroup.map f x) =
      FreeGroup.map f' (FreeGroup.freeGroupCongr eG.toEquiv x) := by
  have he : (FreeGroup.freeGroupCongr eH.toEquiv).toMonoidHom.comp (FreeGroup.map f) =
      (FreeGroup.map f').comp (FreeGroup.freeGroupCongr eG.toEquiv).toMonoidHom := by
    apply FreeGroup.ext_hom
    intro g
    have hg : f' (eG g) = eH (f g) := DFunLike.congr_fun h g
    simp [FreeGroup.freeGroupCongr, hg]
  exact DFunLike.congr_fun he x

include h in
private theorem hopfRelatorLifts_of_mulEquiv_square (hf : HasHopfRelatorLifts f) : HasHopfRelatorLifts f' := by
  intro r' hr' hc'
  let EG := FreeGroup.freeGroupCongr eG.toEquiv
  let EH := FreeGroup.freeGroupCongr eH.toEquiv
  let r := EH.symm r'
  have hr : freeEvaluation H r = 1 := by
    apply eH.injective
    rw [← freeCongr_evaluation, map_one]
    exact (congrArg (freeEvaluation H') (EH.apply_symm_apply r')).trans hr'
  have hmapH : (commutator (FreeGroup H)).map EH.toMonoidHom = commutator (FreeGroup H') := by
    rw [commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective EH.toMonoidHom EH.surjective, ← commutator_def]
  have hc : r ∈ commutator (FreeGroup H) := Subgroup.mem_map_equiv.mp (hmapH.symm ▸ hc')
  obtain ⟨s, hs, hcs, hrel⟩ := hf r hr hc
  refine ⟨EG s, ?_, ?_, ?_⟩
  · rw [show freeEvaluation G' (EG s) = eG (freeEvaluation G s) from freeCongr_evaluation eG s, hs, map_one]
  · have hmapG : (commutator (FreeGroup G)).map EG.toMonoidHom = commutator (FreeGroup G') := by
      rw [commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective EG.toMonoidHom EG.surjective, ← commutator_def]
    exact hmapG ▸ Subgroup.mem_map_of_mem EG.toMonoidHom hcs
  · have hmap : (⁅(freeEvaluation H).ker, (⊤ : Subgroup (FreeGroup H))⁆).map EH.toMonoidHom =
        ⁅(freeEvaluation H').ker, (⊤ : Subgroup (FreeGroup H'))⁆ := by
      rw [Subgroup.map_commutator, freeCongr_map_ker eH,
        Subgroup.map_top_of_surjective EH.toMonoidHom EH.surjective]
    have hm := hmap ▸ Subgroup.mem_map_of_mem EH.toMonoidHom hrel
    change EH (FreeGroup.map f s * r⁻¹) ∈ _ at hm
    rw [map_mul, map_inv, freeCongr_natural eG eH h s, show EH r = r' from EH.apply_symm_apply r'] at hm
    exact hm

private theorem abelianization_map_of_mulEquiv_bijective {X : Type u} {Y : Type v} [Group X] [Group Y]
    (e : X ≃* Y) : Function.Bijective (Abelianization.map e.toMonoidHom) := by
  have hleft : Function.LeftInverse (Abelianization.map e.symm.toMonoidHom) (Abelianization.map e.toMonoidHom) := by
    intro x
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator X) x
    change Abelianization.map e.symm.toMonoidHom (Abelianization.map e.toMonoidHom (Abelianization.of z)) =
      Abelianization.of z
    simp only [Abelianization.map_of, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  have hright : Function.RightInverse (Abelianization.map e.symm.toMonoidHom) (Abelianization.map e.toMonoidHom) := by
    intro x
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator Y) x
    change Abelianization.map e.toMonoidHom (Abelianization.map e.symm.toMonoidHom (Abelianization.of z)) =
      Abelianization.of z
    simp only [Abelianization.map_of, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact ⟨hleft.injective, hright.surjective⟩

include h in
/-- An isomorphic square preserves HZ-maps, even when the two rows use different universes. -/
theorem IsHZMap.of_mulEquiv_square (hf : IsHZMap f) : IsHZMap f' := by
  rw [isHZMap_iff_abelianization, integralHomologyMap_two_surjective_iff_hopfRelatorLifts] at hf ⊢
  refine ⟨?_, hopfRelatorLifts_of_mulEquiv_square eG eH h hf.2⟩
  apply (Function.Bijective.of_comp_iff (Abelianization.map f') (abelianization_map_of_mulEquiv_bijective eG)).mp
  change Function.Bijective ((Abelianization.map f').comp (Abelianization.map eG.toMonoidHom))
  rw [Abelianization.map_comp, h, ← Abelianization.map_comp]
  exact (abelianization_map_of_mulEquiv_bijective eH).comp hf.1

end
end HZFormalization
