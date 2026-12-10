import HZFormalization.SurfaceSeparation
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.FinCases

/-! # The uncountable surface family of Lemma 6.5 -/

namespace HZFormalization

noncomputable section

open scoped commutatorElement

private theorem shifted_surface_corrections {G : Type*} [Group G] (a : ℕ → G)
    (h : ∀ n, a (n + 1) * (a n)⁻¹ ∈ lowerCentralSeries G (n + 2)) (n : ℕ) :
    a ((n + 1) - 2) * (a (n - 2))⁻¹ ∈ lowerCentralSeries G n := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n => exact h n

/-- Realize the particular recursive sequence, retaining the zero initial truncation
available from its definition. -/
theorem exists_surface_completion_of_sequence {G : Type*} [Group G]
    {f : G →* IntegralWreath} (hf : Function.Surjective f) {x y : G}
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hx : f x = wreathLamp) (hy : f y = wreathShift) (c : ℕ → ℤ) :
    ∃ r s : Completion G,
      ⁅r, completionUnit G x⁆ * ⁅s, completionUnit G y⁆ = 1 ∧ completionMap f s = 1 ∧
      ∀ n, completionProjection G (n + 2) r = completionProjection G (n + 2)
        (completionUnit G (SurfaceApproximation.sequence hf hgen hx hy c n).first) := by
  let A := SurfaceApproximation.sequence hf hgen hx hy c
  let a (n : ℕ) := (A (n - 2)).first
  let b (n : ℕ) := (A (n - 2)).second
  have hstep := SurfaceApproximation.sequence_advance hf hgen hx hy c
  have ha : ∀ n, a (n + 1) * (a n)⁻¹ ∈ lowerCentralSeries G n :=
    shifted_surface_corrections (fun n => (A n).first) (fun n => (hstep n).firstDifference)
  have hb : ∀ n, b (n + 1) * (b n)⁻¹ ∈ lowerCentralSeries G n :=
    shifted_surface_corrections (fun n => (A n).second) (fun n => (hstep n).secondDifference)
  have hrel (n : ℕ) : ⁅a n, x⁆ * ⁅b n, y⁆ ∈ lowerCentralSeries G n :=
    lowerCentralSeries_antitone (by omega : n ≤ (n - 2) + 3) (A (n - 2)).relation
  refine ⟨completionOfCorrections a ha, completionOfCorrections b hb,
    completion_surface_relation_of_corrections a b x y ha hb hrel, ?_, fun n => ?_⟩
  · apply completion_ext IntegralWreath
    intro n
    rw [completionProjection_map, completionProjection_ofCorrections, ← completionProjection_map,
      completionMap_unit]
    change completionProjection IntegralWreath n (completionUnit IntegralWreath (f (A (n - 2)).second)) = _
    rw [(A (n - 2)).secondKernel, map_one]
  · rw [completionProjection_ofCorrections]
    change completionProjection G (n + 2) (completionUnit G (A ((n + 2) - 2)).first) = _
    rw [Nat.add_sub_cancel]

abbrev SurfaceFreeGroup := FreeGroup (Fin 2)

/-- The free lamp generator in the manuscript. -/
def surfaceFreeX : SurfaceFreeGroup := FreeGroup.of (1 : Fin 2)

/-- The free shift generator in the manuscript. -/
def surfaceFreeY : SurfaceFreeGroup := FreeGroup.of (0 : Fin 2)

/-- Invert the two generator images to account for the manuscript's inverse-first convention. -/
def surfaceWreathMap : SurfaceFreeGroup →* IntegralWreath :=
  FreeGroup.lift fun i : Fin 2 => (freeWreathGenerator i)⁻¹

@[simp] theorem surfaceWreathMap_x : surfaceWreathMap surfaceFreeX = wreathLamp⁻¹ := by
  simp [surfaceWreathMap, surfaceFreeX, freeWreathGenerator]

@[simp] theorem surfaceWreathMap_y : surfaceWreathMap surfaceFreeY = wreathShift⁻¹ := by
  simp [surfaceWreathMap, surfaceFreeY, freeWreathGenerator]

private theorem surfaceWreathMap_surjective : Function.Surjective surfaceWreathMap := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← wreath_closure_generators]
  apply (Subgroup.closure_le _).mpr
  intro g hg
  rcases Set.mem_insert_iff.mp hg with hg | hg
  · subst g
    exact ⟨surfaceFreeY⁻¹, by simp⟩
  · have hg' : g = wreathLamp := Set.mem_singleton_iff.mp hg
    subst g
    exact ⟨surfaceFreeX⁻¹, by simp⟩

private theorem surfaceFree_inverse_generates :
    Subgroup.closure ({surfaceFreeX⁻¹, surfaceFreeY⁻¹} : Set SurfaceFreeGroup) = ⊤ := by
  apply top_unique
  rw [← FreeGroup.closure_range_of (Fin 2)]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · change surfaceFreeY ∈ _
    have h : surfaceFreeY⁻¹ ∈ Subgroup.closure ({surfaceFreeX⁻¹, surfaceFreeY⁻¹} : Set SurfaceFreeGroup) :=
      Subgroup.subset_closure (by simp)
    exact inv_inv surfaceFreeY ▸ Subgroup.inv_mem _ h
  · change surfaceFreeX ∈ _
    have h : surfaceFreeX⁻¹ ∈ Subgroup.closure ({surfaceFreeX⁻¹, surfaceFreeY⁻¹} : Set SurfaceFreeGroup) :=
      Subgroup.subset_closure (by simp)
    exact inv_inv surfaceFreeX ▸ Subgroup.inv_mem _ h

private theorem surfaceWreathMap_x_inv : surfaceWreathMap surfaceFreeX⁻¹ = wreathLamp := by simp

private theorem surfaceWreathMap_y_inv : surfaceWreathMap surfaceFreeY⁻¹ = wreathShift := by simp

/-- The surface homomorphism with the generator values in Lemma 6.5. -/
def surfacePsi : Completion SurfaceFreeGroup →* RationalSeriesGroup :=
  surfaceSeriesMap surfaceWreathMap (-1) (-1)

@[simp] theorem surfacePsi_x : surfacePsi (completionUnit SurfaceFreeGroup surfaceFreeX) =
    ⟨Multiplicative.ofAdd (1 : PowerSeries ℚ), 1⟩ := by
  rw [surfacePsi, surfaceSeriesMap_unit, surfaceWreathMap_x, map_inv, wreathToRationalSeries_lamp]
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.inv_left, inv_one, map_one, MulAut.one_apply]
    change Multiplicative.ofAdd (-(PowerSeries.C (-1))) = _
    simp
  · rw [SemidirectProduct.inv_right, inv_one]

@[simp] theorem surfacePsi_y : surfacePsi (completionUnit SurfaceFreeGroup surfaceFreeY) =
    ⟨1, Multiplicative.ofAdd (1 : ℚ)⟩ := by
  rw [surfacePsi, surfaceSeriesMap_unit, surfaceWreathMap_y, map_inv, wreathToRationalSeries_shift]
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.inv_left, inv_one, map_one]
  · rfl

/-- The manuscript's inverse-first element commutator. -/
def inverseFirstCommutator {G : Type*} [Group G] (a b : G) : G := a⁻¹ * b⁻¹ * a * b

private def prescribedBits (ε : ℕ → Bool) (d : ℕ) : ℤ :=
  (ε ((d - 2) / 2)).toNat

private theorem uncountable_binary_sequences : Uncountable (ℕ → Bool) := by
  rw [uncountable_iff_forall_not_surjective]
  intro f hf
  obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
  have h := congrFun hn n
  cases hv : f n n <;> simp [hv] at h

/-- Lemma 6.5. There is an uncountable set of rational series occurring as first entries
of the surface relation, with the second entry mapping to the identity. -/
theorem exists_uncountable_surface_series : ∃ S : Set (PowerSeries ℚ), ¬ S.Countable ∧
    ∀ P ∈ S, ∃ r s : Completion SurfaceFreeGroup,
      inverseFirstCommutator r (completionUnit SurfaceFreeGroup surfaceFreeX) *
        inverseFirstCommutator s (completionUnit SurfaceFreeGroup surfaceFreeY) = 1 ∧
      surfacePsi r = ⟨Multiplicative.ofAdd P, 1⟩ ∧ surfacePsi s = 1 := by
  let A (ε : ℕ → Bool) := SurfaceApproximation.sequence surfaceWreathMap_surjective
    surfaceFree_inverse_generates surfaceWreathMap_x_inv surfaceWreathMap_y_inv (prescribedBits ε)
  have hExist (ε : ℕ → Bool) : ∃ r s : Completion SurfaceFreeGroup,
      ⁅r, completionUnit SurfaceFreeGroup surfaceFreeX⁻¹⁆ *
        ⁅s, completionUnit SurfaceFreeGroup surfaceFreeY⁻¹⁆ = 1 ∧
      completionMap surfaceWreathMap s = 1 ∧
      ∀ n, completionProjection SurfaceFreeGroup (n + 2) r =
        completionProjection SurfaceFreeGroup (n + 2) (completionUnit SurfaceFreeGroup (A ε n).first) :=
    exists_surface_completion_of_sequence surfaceWreathMap_surjective surfaceFree_inverse_generates
      surfaceWreathMap_x_inv surfaceWreathMap_y_inv (prescribedBits ε)
  choose r s hrel hker hproj using hExist
  let series (ε : ℕ → Bool) : PowerSeries ℚ := -(surfacePsi (r ε)).left.toAdd
  have hinj : Function.Injective series := by
    intro ε ε' heq
    have hstep (ε : ℕ → Bool) := SurfaceApproximation.sequence_advance surfaceWreathMap_surjective
      surfaceFree_inverse_generates surfaceWreathMap_x_inv surfaceWreathMap_y_inv (prescribedBits ε)
    have hcoeff := surface_coefficients_eq_of_same_series (hstep ε) (hstep ε') (by rfl)
      (hproj ε) (hproj ε') (by norm_num : (-1 : ℚ) ≠ 0) (by norm_num : (-1 : ℚ) ≠ 0)
      (neg_injective heq)
    funext n
    have heven : Even (2 * n + 2) := ⟨n + 1, by omega⟩
    have h := hcoeff (2 * n) heven
    have hi : (2 * n + 2 - 2) / 2 = n := by omega
    simp only [prescribedBits, hi] at h
    cases hε : ε n <;> cases hε' : ε' n <;> simp [hε, hε'] at h ⊢
  refine ⟨Set.range series, ?_, ?_⟩
  · letI : Uncountable (ℕ → Bool) := uncountable_binary_sequences
    let embed : (ℕ → Bool) → Set.range series := fun ε => ⟨series ε, ⟨ε, rfl⟩⟩
    have hembed : Function.Injective embed := fun _ _ h => hinj (congrArg Subtype.val h)
    letI : Uncountable (Set.range series) := hembed.uncountable
    exact not_countable
  · rintro _ ⟨ε, rfl⟩
    refine ⟨(r ε)⁻¹, (s ε)⁻¹, ?_, ?_, ?_⟩
    · simpa only [inverseFirstCommutator, inv_inv, map_inv, commutatorElement_def] using hrel ε
    · have hright : (surfacePsi (r ε)).right = 1 :=
        surfaceSeriesMap_right_eq_one_of_approximation (A ε 0) (-1) (-1) (hproj ε 0)
      rw [map_inv]
      apply SemidirectProduct.ext
      · rw [SemidirectProduct.inv_left, hright, inv_one, map_one, MulAut.one_apply]
        rfl
      · rw [SemidirectProduct.inv_right, hright, inv_one]
    · rw [map_inv]
      change (completionWreathToRationalSeries (-1) (-1) (completionMap surfaceWreathMap (s ε)))⁻¹ = 1
      rw [hker ε, map_one, inv_one]

end
end HZFormalization
