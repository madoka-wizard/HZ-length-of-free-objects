import HZFormalization.BalancedUniverse
import HZFormalization.HZMapUniverse
import HZFormalization.LocalizationConstruction

/-! # Transport of localization across group universes -/
namespace HZFormalization
universe u v
/-- Transport a localization through an isomorphic square across group universes. -/
theorem IsHZLocalization.of_mulEquiv_square {G E : Type u} {G' E' : Type v}
    [Group G] [Group E] [Group G'] [Group E'] {η : G →* E} {η' : G' →* E'}
    (hη : IsHZLocalization η) (eG : G ≃* G') (eE : E ≃* E')
    (h : η'.comp eG.toMonoidHom = eE.toMonoidHom.comp η) : IsHZLocalization η' :=
  ⟨hη.hzMap.of_mulEquiv_square eG eE h,
    (isHZLocal_iff_of_mulEquiv eE).mp hη.localTarget⟩

namespace IsHZLocalization

variable {G L : Type u} [Group G] [Group L] {η : G →* L}
variable {K : Type v} [Group K]

/-- The extension property is independent of the target universe. -/
theorem existsUnique_liftAcross (hη : IsHZLocalization η) (hK : IsHZLocal K)
    (f : G →* K) : ∃! l : L →* K, l.comp η = f := by
  let eG : G ≃* ULift.{v} G := MulEquiv.ulift.symm
  let eL : L ≃* ULift.{v} L := MulEquiv.ulift.symm
  let eK : K ≃* ULift.{u} K := MulEquiv.ulift.symm
  let η' := eL.toMonoidHom.comp (η.comp eG.symm.toMonoidHom)
  have hη' : IsHZLocalization η' := hη.of_mulEquiv_square eG eL (by ext x; rfl)
  have hK' : IsHZLocal (ULift.{u} K) := (isHZLocal_iff_of_mulEquiv eK).mp hK
  let f' := eK.toMonoidHom.comp (f.comp eG.symm.toMonoidHom)
  obtain ⟨l, hl, hu⟩ := hη'.existsUnique_lift hK' f'
  let l₀ := eK.symm.toMonoidHom.comp (l.comp eL.toMonoidHom)
  refine ⟨l₀, ?_, ?_⟩
  · apply MonoidHom.ext
    intro x
    have hx := DFunLike.congr_fun hl (eG x)
    change l (eL (η x)) = eK (f x) at hx
    change eK.symm (l (eL (η x))) = f x
    rw [hx, eK.symm_apply_apply]
  · intro g hg
    let g' := eK.toMonoidHom.comp (g.comp eL.symm.toMonoidHom)
    have hg' : g'.comp η' = f' := by
      apply MonoidHom.ext
      intro x
      exact congrArg eK (DFunLike.congr_fun hg (eG.symm x))
    have he := hu g' hg'
    apply MonoidHom.ext
    intro y
    apply eK.injective
    have hy := DFunLike.congr_fun he (eL y)
    simpa only [g', l₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply] using hy

/-- Extension to a local target in any universe. -/
noncomputable def liftAcross (hη : IsHZLocalization η) (hK : IsHZLocal K)
    (f : G →* K) : L →* K := (hη.existsUnique_liftAcross hK f).choose

@[simp] theorem liftAcross_comp (hη : IsHZLocalization η) (hK : IsHZLocal K)
    (f : G →* K) : (hη.liftAcross hK f).comp η = f :=
  (hη.existsUnique_liftAcross hK f).choose_spec.1

theorem hom_extAcross (hη : IsHZLocalization η) (hK : IsHZLocal K)
    {f g : L →* K} (h : f.comp η = g.comp η) : f = g := by
  obtain ⟨l, _, hu⟩ := hη.existsUnique_liftAcross hK (g.comp η)
  exact (hu f h).trans (hu g rfl).symm

end IsHZLocalization

/-- The localization functor on homomorphisms between arbitrary universes. -/
noncomputable def localizationMapAcross {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) : LocalizationGroup G →* LocalizationGroup H :=
  (localizationUnit_isHZLocalization G).liftAcross
    (localizationUnit_isHZLocalization H).localTarget ((localizationUnit H).comp f)

@[simp] theorem localizationMapAcross_comp_unit {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) : (localizationMapAcross f).comp (localizationUnit G) =
      (localizationUnit H).comp f := (localizationUnit_isHZLocalization G).liftAcross_comp
    (localizationUnit_isHZLocalization H).localTarget ((localizationUnit H).comp f)

@[simp] theorem localizationMapAcross_unit {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) (x : G) : localizationMapAcross f (localizationUnit G x) =
      localizationUnit H (f x) := DFunLike.congr_fun (localizationMapAcross_comp_unit f) x

universe w

theorem localizationMapAcross_comp {G : Type u} {H : Type v} {K : Type w}
    [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) :
    localizationMapAcross (g.comp f) = (localizationMapAcross g).comp (localizationMapAcross f) := by
  apply (localizationUnit_isHZLocalization G).hom_extAcross
    (localizationUnit_isHZLocalization K).localTarget
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, localizationMapAcross_unit]

@[simp] theorem localizationMapAcross_eq {G H : Type u} [Group G] [Group H] (f : G →* H) :
    localizationMapAcross f = localizationMap f := by
  apply (localizationUnit_isHZLocalization G).hom_ext
    (localizationUnit_isHZLocalization H).localTarget
  rw [localizationMapAcross_comp_unit, localizationMap_comp_unit]

end HZFormalization
