import HZFormalization.CentralLocality
import HZFormalization.Completion
import HZFormalization.LowerCentralFinite

/-! # Locality of the pronilpotent completion and comparison with a localization -/

universe u

namespace HZFormalization

theorem isHZLocal_finiteCentralQuotient (G : Type u) [Group G] (n : ℕ) :
    IsHZLocal (FiniteCentralQuotient G n) := by
  have h : lowerCentralSeries (FiniteCentralQuotient G n) n = ⊥ := by
    calc
      _ = lowerCentral (FiniteCentralQuotient G n) (↑(n + 1) : Ordinal.{0}) :=
        (lowerCentral_natCast_succ (FiniteCentralQuotient G n) n).symm
      _ = ⊥ := lowerCentral_quotient_stage_eq_bot (G := G) _
  letI : Group.IsNilpotent (FiniteCentralQuotient G n) := nilpotent_iff_lowerCentralSeries.mpr ⟨n, h⟩
  intro A B _ _ f hf
  exact isHZLocal_of_isNilpotent (FiniteCentralQuotient G n) f hf

/-- The inverse limit of the finite lower central quotients is HZ-local. -/
theorem isHZLocal_completion (G : Type u) [Group G] : IsHZLocal (Completion G) := by
  intro A B _ _ f hf
  constructor
  · intro a b hab
    change a.comp f = b.comp f at hab
    apply MonoidHom.ext
    intro x
    apply completion_ext G
    intro n
    let p := completionProjection G n
    have h : p.comp a = p.comp b := by
      apply (isHZLocal_finiteCentralQuotient G n f hf).1
      change (p.comp a).comp f = (p.comp b).comp f
      rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, hab]
    exact DFunLike.congr_fun h x
  · intro a
    choose b hb using fun n => (isHZLocal_finiteCentralQuotient G n f hf).2
      ((completionProjection G n).comp a)
    have hcompat (i j : ℕ) (h : i ≤ j) : (finiteTransition G h).comp (b j) = b i := by
      apply (isHZLocal_finiteCentralQuotient G i f hf).1
      change ((finiteTransition G h).comp (b j)).comp f = (b i).comp f
      have hbi : (b i).comp f = (completionProjection G i).comp a := hb i
      have hbj : (b j).comp f = (completionProjection G j).comp a := hb j
      rw [MonoidHom.comp_assoc, hbi, hbj]
      exact MonoidHom.ext fun x => completion_compatible G (a x) h
    refine ⟨completionLift G b (fun i j h x => DFunLike.congr_fun (hcompat i j h) x), ?_⟩
    apply MonoidHom.ext
    intro x
    apply completion_ext G
    intro n
    exact DFunLike.congr_fun (hb n) x

namespace IsHZLocalization

variable {G H L M : Type u} [Group G] [Group H] [Group L] [Group M]
variable {η : G →* L} (hη : IsHZLocalization η)
include hη

/-- The canonical homomorphism from a local target to the completion of the source. -/
noncomputable def toCompletion : L →* Completion G :=
  hη.lift (isHZLocal_completion G) (completionUnit G)

@[simp] theorem toCompletion_comp : hη.toCompletion.comp η = completionUnit G :=
  hη.lift_comp (isHZLocal_completion G) (completionUnit G)

theorem toCompletion_natural (f : G →* H) {κ : H →* M} (hκ : IsHZLocalization κ) :
    hκ.toCompletion.comp (hη.lift hκ.localTarget (κ.comp f)) =
      (completionMap f).comp hη.toCompletion := by
  apply hη.hom_ext (isHZLocal_completion H)
  rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, hη.lift_comp, hη.toCompletion_comp,
    ← MonoidHom.comp_assoc, hκ.toCompletion_comp]
  exact MonoidHom.ext fun x => (completionMap_unit f x).symm

theorem completionMap_toCompletion : (completionMap η).comp hη.toCompletion = completionUnit L := by
  apply hη.hom_ext (isHZLocal_completion L)
  rw [MonoidHom.comp_assoc, hη.toCompletion_comp]
  exact MonoidHom.ext fun x => completionMap_unit η x

/-- The kernel of the comparison is the first infinite lower central term. -/
theorem toCompletion_ker : hη.toCompletion.ker = lowerCentral L Ordinal.omega0.{0} := by
  apply le_antisymm
  · intro x hx
    rw [← completionUnit_ker L]
    apply MonoidHom.mem_ker.mpr
    have h : completionMap η (hη.toCompletion x) = completionUnit L x :=
      DFunLike.congr_fun hη.completionMap_toCompletion x
    rw [← h, MonoidHom.mem_ker.mp hx, map_one]
  · intro x hx
    have h := lowerCentral_mem_map hη.toCompletion hx
    rw [lowerCentral_completion_omega0_eq_bot, Subgroup.mem_bot] at h
    exact MonoidHom.mem_ker.mpr h

/-- The canonical comparison of the first infinite stage with the completion. -/
noncomputable def omegaStageToCompletion : LowerCentralQuotient L Ordinal.omega0.{0} →* Completion G :=
  QuotientGroup.lift _ hη.toCompletion hη.toCompletion_ker.ge

theorem omegaStageToCompletion_injective : Function.Injective hη.omegaStageToCompletion := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral L Ordinal.omega0.{0}) x
  apply (QuotientGroup.eq_one_iff y).mpr
  rw [← hη.toCompletion_ker]
  exact MonoidHom.mem_ker.mpr hx

end IsHZLocalization

end HZFormalization
