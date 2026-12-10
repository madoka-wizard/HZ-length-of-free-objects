import HZFormalization.IteratedResidual
import HZFormalization.LocalCompletion

/-! # Locality of the groups in the iterated residual tower -/

universe u

namespace HZFormalization

variable {G H : Type u} [Group G] [Group H]

/-- Locality is invariant under abstract group isomorphism. -/
theorem IsHZLocal.of_mulEquiv (hG : IsHZLocal G) (e : G ≃* H) : IsHZLocal H := by
  intro A B _ _ f hf
  constructor
  · intro g g' hg
    have h : (e.symm.toMonoidHom.comp g).comp f = (e.symm.toMonoidHom.comp g').comp f := by
      simpa only [MonoidHom.comp_assoc] using congrArg (e.symm.toMonoidHom.comp) hg
    exact MonoidHom.ext fun x => e.symm.injective (DFunLike.congr_fun ((hG f hf).1 h) x)
  · intro g
    obtain ⟨l, hl⟩ := (hG f hf).2 (e.symm.toMonoidHom.comp g)
    refine ⟨e.toMonoidHom.comp l, MonoidHom.ext fun x => ?_⟩
    have hx : l (f x) = e.symm (g x) := DFunLike.congr_fun hl x
    change e (l (f x)) = g x
    rw [hx, e.apply_symm_apply]

/-- The nilpotent residual is local when the original group is local. -/
theorem IsHZLocal.nilpotentResidual (hG : IsHZLocal G) :
    IsHZLocal (lowerCentral G Ordinal.omega0.{0}) := by
  rw [← completionUnit_ker]
  exact hG.ker (isHZLocal_completion G) (completionUnit G)

private theorem lowerCentral_omega0_universe (K : Type u) [Group K] :
    lowerCentral K Ordinal.omega0.{u} = lowerCentral K Ordinal.omega0.{0} := by
  simp only [lowerCentral_omega0, lowerCentral_natCast_succ]

/-- Every iterated residual of a local group is local. -/
theorem IsHZLocal.iteratedResidual (hG : IsHZLocal G) (k : ℕ) :
    IsHZLocal (HZFormalization.iteratedResidual G k) := by
  induction k with
  | zero => exact hG.of_mulEquiv Subgroup.topEquiv.symm
  | succ k ih =>
    let Q := HZFormalization.iteratedResidual G k
    have hω : IsHZLocal (lowerCentral Q Ordinal.omega0.{u}) := by
      rw [lowerCentral_omega0_universe]
      exact ih.nilpotentResidual
    let e : lowerCentral Q Ordinal.omega0.{u} ≃* HZFormalization.iteratedResidual G (k + 1) :=
      (lowerCentral Q Ordinal.omega0.{u}).equivMapOfInjective Q.subtype Q.subtype_injective
    intro A C _ _ f hf
    exact IsHZLocal.of_mulEquiv hω e f hf

/-- The first step is the usual nilpotent residual inside the ambient group. -/
theorem iteratedResidual_one (G : Type u) [Group G] :
    iteratedResidual G 1 = lowerCentral G Ordinal.omega0.{0} := by
  change (lowerCentral (⊤ : Subgroup G) Ordinal.omega0.{u}).map (⊤ : Subgroup G).subtype = _
  rw [← lowerCentral_omega0_universe G]
  exact lowerCentral_map_equiv (Subgroup.topEquiv (G := G)) _

theorem iteratedResidual_succ_le (k : ℕ) :
    iteratedResidual G (k + 1) ≤ iteratedResidual G k := by
  rw [iteratedResidual]
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- Membership in the next ambient residual is membership in the internal residual. -/
theorem mem_iteratedResidual_succ_iff (k : ℕ) (x : iteratedResidual G k) :
    (x : G) ∈ iteratedResidual G (k + 1) ↔
      x ∈ lowerCentral (iteratedResidual G k) Ordinal.omega0.{0} := by
  rw [iteratedResidual, lowerCentral_omega0_universe, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, heq⟩
    exact (Subtype.ext heq : y = x) ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

end HZFormalization
