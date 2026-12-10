import HZFormalization.RationalSeriesFiltration
import HZFormalization.SurfaceFamily

/-! # Transporting the surface relation through the comparison homomorphisms -/

universe u

namespace HZFormalization

noncomputable section

/-- The abelianization input follows from the localization-to-completion surjectivity
in the finitely generated comparison. -/
theorem IsHZLocalization.completionUnit_abelianization_surjective {G L : Type u}
    [Group G] [Group L] {η : G →* L} (hη : IsHZLocalization η)
    (hs : Function.Surjective hη.toCompletion) :
    Function.Surjective (Abelianization.map (completionUnit G)) := by
  have hmap : Function.Surjective (Abelianization.map hη.toCompletion) := by
    intro x
    have hq : Function.Surjective (Abelianization.of : Completion G →* Abelianization (Completion G)) :=
      QuotientGroup.mk'_surjective (commutator (Completion G))
    obtain ⟨y, rfl⟩ := hq x
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨Abelianization.of z, Abelianization.map_of _ _⟩
  rw [← hη.toCompletion_comp, ← Abelianization.map_comp]
  exact hmap.comp ((isHZMap_iff_abelianization η).mp hη.hzMap).1.2

/-- Multiplying the lamp by a fixed rational series commutes with every exponential action. -/
def rationalSeriesScale (F : PowerSeries ℚ) : RationalSeriesGroup →* RationalSeriesGroup :=
  let l : PowerSeries ℚ →+ PowerSeries ℚ :=
    { toFun := fun P => F * P
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  SemidirectProduct.map l.toMultiplicative (MonoidHom.id _) (by
    intro a
    apply MonoidHom.ext
    intro P
    apply Multiplicative.toAdd.injective
    change F * (PowerSeries.rescale a.toAdd (PowerSeries.exp ℚ) * P.toAdd) =
      PowerSeries.rescale a.toAdd (PowerSeries.exp ℚ) * (F * P.toAdd)
    ac_rfl)

@[simp] theorem rationalSeriesScale_lamp (F P : PowerSeries ℚ) :
    rationalSeriesScale F ⟨Multiplicative.ofAdd P, 1⟩ = ⟨Multiplicative.ofAdd (F * P), 1⟩ := rfl

@[simp] theorem rationalSeriesScale_shift (F : PowerSeries ℚ) (u : Multiplicative ℚ) :
    rationalSeriesScale F ⟨1, u⟩ = ⟨1, u⟩ := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    change F * 0 = 0
    exact mul_zero _
  · rfl

/-- In a residually nilpotent target, the two generator values determine the map from the
completed rank-two free group, conditional on its abelianization comparison. -/
theorem surface_completion_hom_ext {H : Type} [Group H] (hH : IsResiduallyNilpotent H)
    (hab : Function.Surjective (Abelianization.map (completionUnit SurfaceFreeGroup)))
    {g h : Completion SurfaceFreeGroup →* H}
    (hx : g (completionUnit SurfaceFreeGroup surfaceFreeX) = h (completionUnit SurfaceFreeGroup surfaceFreeX))
    (hy : g (completionUnit SurfaceFreeGroup surfaceFreeY) = h (completionUnit SurfaceFreeGroup surfaceFreeY)) : g = h := by
  apply hom_ext_of_abelianization_surjective_residuallyNilpotent (completionUnit SurfaceFreeGroup) hab hH
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact hy
  · exact hx

/-- Compare a map from the completed free group with a map through the exponential model
and transport the entire uncountable surface family. -/
theorem exists_surface_family_of_comparison {H : Type} [Group H] (hH : IsResiduallyNilpotent H)
    (hab : Function.Surjective (Abelianization.map (completionUnit SurfaceFreeGroup)))
    (ν : Completion SurfaceFreeGroup →* H) (θ : RationalSeriesGroup →* H)
    (hx : ν (completionUnit SurfaceFreeGroup surfaceFreeX) = θ ⟨Multiplicative.ofAdd (1 : PowerSeries ℚ), 1⟩)
    (hy : ν (completionUnit SurfaceFreeGroup surfaceFreeY) = θ ⟨1, Multiplicative.ofAdd (1 : ℚ)⟩) :
    ∃ S : Set (PowerSeries ℚ), ¬ S.Countable ∧ ∀ P ∈ S, ∃ r s : Completion SurfaceFreeGroup,
      inverseFirstCommutator r (completionUnit SurfaceFreeGroup surfaceFreeX) *
        inverseFirstCommutator s (completionUnit SurfaceFreeGroup surfaceFreeY) = 1 ∧
      ν r = θ ⟨Multiplicative.ofAdd P, 1⟩ ∧ ν s = 1 := by
  have hν : ν = θ.comp surfacePsi := by
    apply surface_completion_hom_ext hH hab
    · simpa only [MonoidHom.comp_apply, surfacePsi_x] using hx
    · simpa only [MonoidHom.comp_apply, surfacePsi_y] using hy
  obtain ⟨S, hS, hw⟩ := exists_uncountable_surface_series
  refine ⟨S, hS, fun P hP => ?_⟩
  obtain ⟨r, s, hrel, hr, hs⟩ := hw P hP
  refine ⟨r, s, hrel, ?_, ?_⟩
  · rw [hν, MonoidHom.comp_apply, hr]
  · rw [hν, MonoidHom.comp_apply, hs, map_one]

/-- The homomorphism comparison for equation (6.14), in the exponential coordinate. -/
theorem exists_base_surface_comparison {G : Type} [Group G]
    (hab : Function.Surjective (Abelianization.map (completionUnit SurfaceFreeGroup)))
    (π : Completion G →* RationalSeriesGroup) (p a : Completion G) (F : PowerSeries ℚ)
    (hp : π p = ⟨Multiplicative.ofAdd F, 1⟩) (ha : π a = ⟨1, Multiplicative.ofAdd (1 : ℚ)⟩) :
    ∃ θ : Completion SurfaceFreeGroup →* Completion G,
      θ (completionUnit SurfaceFreeGroup surfaceFreeX) = p ∧
      θ (completionUnit SurfaceFreeGroup surfaceFreeY) = a ∧
      π.comp θ = (rationalSeriesScale F).comp surfacePsi := by
  let f : SurfaceFreeGroup →* Completion G := FreeGroup.lift fun i : Fin 2 => if i = 1 then p else a
  obtain ⟨lift, hlift⟩ := exists_completion_extension_to_completion f
  have hx : lift (completionUnit SurfaceFreeGroup surfaceFreeX) = p := by
    have h := DFunLike.congr_fun hlift surfaceFreeX
    simpa [f, surfaceFreeX] using h
  have hy : lift (completionUnit SurfaceFreeGroup surfaceFreeY) = a := by
    have h := DFunLike.congr_fun hlift surfaceFreeY
    simpa [f, surfaceFreeY] using h
  refine ⟨lift, hx, hy, ?_⟩
  apply surface_completion_hom_ext isResiduallyNilpotent_rationalSeriesGroup hab
  · simp only [MonoidHom.comp_apply, hx, hp, surfacePsi_x, rationalSeriesScale_lamp, mul_one]
  · simp only [MonoidHom.comp_apply, hy, ha, surfacePsi_y, rationalSeriesScale_shift]

/-- A single uncountable surface family works for all choices of the pure lamp in (6.14). -/
theorem exists_uniform_base_surface_family_in_completion {G : Type} [Group G]
    (hab : Function.Surjective (Abelianization.map (completionUnit SurfaceFreeGroup)))
    (π : Completion G →* RationalSeriesGroup) (a : Completion G)
    (ha : π a = ⟨1, Multiplicative.ofAdd (1 : ℚ)⟩) :
    ∃ S : Set (PowerSeries ℚ), ¬ S.Countable ∧ ∀ P ∈ S, ∀ (p : Completion G) (F : PowerSeries ℚ),
      π p = ⟨Multiplicative.ofAdd F, 1⟩ → ∃ r s : Completion G,
        inverseFirstCommutator r p * inverseFirstCommutator s a = 1 ∧
        π r = ⟨Multiplicative.ofAdd (F * P), 1⟩ ∧ π s = 1 := by
  obtain ⟨S, hS, hw⟩ := exists_uncountable_surface_series
  refine ⟨S, hS, fun P hP p F hp => ?_⟩
  obtain ⟨lift, hx, hy, hlift⟩ := exists_base_surface_comparison hab π p a F hp ha
  obtain ⟨r, s, hrel, hr, hs⟩ := hw P hP
  refine ⟨lift r, lift s, ?_, ?_, ?_⟩
  · simpa only [inverseFirstCommutator, map_mul, map_inv, map_one, hx, hy] using congrArg lift hrel
  · change (π.comp lift) r = _
    rw [hlift, MonoidHom.comp_apply, hr, rationalSeriesScale_lamp]
  · change (π.comp lift) s = _
    rw [hlift, MonoidHom.comp_apply, hs, map_one]

/-- The comparison of equation (6.14), for a fixed pure lamp and shift. -/
theorem exists_base_surface_family_in_completion {G : Type} [Group G]
    (hab : Function.Surjective (Abelianization.map (completionUnit SurfaceFreeGroup)))
    (π : Completion G →* RationalSeriesGroup) (p a : Completion G) (F : PowerSeries ℚ)
    (hp : π p = ⟨Multiplicative.ofAdd F, 1⟩) (ha : π a = ⟨1, Multiplicative.ofAdd (1 : ℚ)⟩) :
    ∃ S : Set (PowerSeries ℚ), ¬ S.Countable ∧ ∀ P ∈ S, ∃ r s : Completion G,
      inverseFirstCommutator r p * inverseFirstCommutator s a = 1 ∧
      π r = ⟨Multiplicative.ofAdd (F * P), 1⟩ ∧ π s = 1 := by
  obtain ⟨S, hS, hw⟩ := exists_uniform_base_surface_family_in_completion hab π a ha
  exact ⟨S, hS, fun P hP => hw P hP p F hp⟩

/-- The comparison of equation (6.16), with the insertion action and affine map as inputs.
Only the lowering, separated filtration is required of the insertion target. -/
theorem exists_surface_family_in_filtered_semidirect {M A : Type} [CommGroup M] [CommGroup A]
    (action : A →* MulAut M) (N : ℕ → Subgroup M) (hzero : N 0 = ⊤)
    (hstep : ∀ n (a : A) (m : M), m ∈ N n → action a m * m⁻¹ ∈ N (n + 1))
    (hsep : ∀ m : M, (∀ n, m ∈ N n) → m = 1)
    (hab : Function.Surjective (Abelianization.map (completionUnit SurfaceFreeGroup)))
    (ν : Completion SurfaceFreeGroup →* M ⋊[action] A) (θ : RationalSeriesGroup →* M ⋊[action] A)
    (hx : ν (completionUnit SurfaceFreeGroup surfaceFreeX) = θ ⟨Multiplicative.ofAdd (1 : PowerSeries ℚ), 1⟩)
    (hy : ν (completionUnit SurfaceFreeGroup surfaceFreeY) = θ ⟨1, Multiplicative.ofAdd (1 : ℚ)⟩) :
    ∃ S : Set (PowerSeries ℚ), ¬ S.Countable ∧ ∀ P ∈ S, ∃ r s : Completion SurfaceFreeGroup,
      inverseFirstCommutator r (completionUnit SurfaceFreeGroup surfaceFreeX) *
        inverseFirstCommutator s (completionUnit SurfaceFreeGroup surfaceFreeY) = 1 ∧
      ν r = θ ⟨Multiplicative.ofAdd P, 1⟩ ∧ ν s = 1 :=
  exists_surface_family_of_comparison (isResiduallyNilpotent_semidirect_of_filtered action N hzero hstep hsep)
    hab ν θ hx hy

end
end HZFormalization
