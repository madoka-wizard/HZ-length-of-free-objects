import HZFormalization.WreathLaurent
import HZFormalization.Completion

/-! # Finite corrections and limits for the surface relation -/

namespace HZFormalization

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The completion unit projected to a finite stage kills exactly that finite lower central term. -/
theorem completionProjection_unit_eq_one_iff (n : ℕ) (x : G) :
    completionProjection G n (completionUnit G x) = 1 ↔ x ∈ lowerCentralSeries G n := by
  rw [completionProjection_unit, ← MonoidHom.mem_ker, QuotientGroup.ker_mk',
    lowerCentral_natCast_succ]

/-- The image of a finite lower central term is central in the next finite quotient. -/
theorem completionProjection_unit_mem_center (n : ℕ) {d : G}
    (hd : d ∈ lowerCentralSeries G n) :
    completionProjection G (n + 1) (completionUnit G d) ∈
      Subgroup.center (FiniteCentralQuotient G (n + 1)) := by
  let q := (completionProjection G (n + 1)).comp (completionUnit G)
  change q d ∈ Subgroup.center _
  apply Subgroup.mem_center_iff.mpr
  intro z
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective _
  obtain ⟨g, rfl⟩ := hsurj z
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  apply (completionProjection_unit_eq_one_iff _ _).mpr
  change ⁅g, d⁆ ∈ ⁅lowerCentralSeries G n, (⊤ : Subgroup G)⁆
  rw [Subgroup.commutator_comm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hd

/-- A surjection is surjective on the zero-indexed finite lower central subgroups. -/
theorem lowerCentralSeries_map_eq_of_surjective {H : Type*} [Group H]
    (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    (lowerCentralSeries G n).map f = lowerCentralSeries H n := by
  induction n with
  | zero => exact Subgroup.map_top_of_surjective f hf
  | succ n ih =>
    change (⁅lowerCentralSeries G n, (⊤ : Subgroup G)⁆).map f =
      ⁅lowerCentralSeries H n, (⊤ : Subgroup H)⁆
    rw [Subgroup.map_commutator, ih, Subgroup.map_top_of_surjective f hf]

private theorem commutator_mul_center_right {K : Type*} [Group K]
    (b c y : K) (hc : c ∈ Subgroup.center K) : ⁅b * c, y⁆ = ⁅b, y⁆ := by
  have hcomm : y * c = c * y := Subgroup.mem_center_iff.mp hc y
  calc
    ⁅b * c, y⁆ = b * (c * y * c⁻¹) * b⁻¹ * y⁻¹ := by
      simp [commutatorElement_def, mul_inv_rev, mul_assoc]
    _ = ⁅b, y⁆ := by rw [← hcomm, mul_inv_cancel_right, ← commutatorElement_def]

/-- If the lamp image of a commutator correction starts one stage deeper, that image can
be removed completely. The correction itself is preserved in its leading finite quotient,
and its commutators are preserved in the next quotient. -/
theorem exists_wreath_kernel_correction (f : G →* IntegralWreath) (hf : Function.Surjective f)
    {n : ℕ} (hn : 0 < n) {b : G} (hb : b ∈ lowerCentralSeries G n)
    (hc : ⁅f b, wreathShift⁆ ∈ lowerCentralSeries IntegralWreath (n + 2)) :
    ∃ b', b' ∈ lowerCentralSeries G n ∧ f b' = 1 ∧
      completionProjection G (n + 1) (completionUnit G b') =
        completionProjection G (n + 1) (completionUnit G b) ∧
      ∀ y : G, completionProjection G (n + 2) (completionUnit G ⁅b', y⁆) =
        completionProjection G (n + 2) (completionUnit G ⁅b, y⁆) := by
  have hfb : f b ∈ lowerCentralSeries IntegralWreath n :=
    lowerCentralSeries.map f n (Subgroup.mem_map_of_mem f hb)
  have hr : (f b).right = 1 := ((wreath_mem_lowerCentralSeries_iff hn _).mp hfb).1
  have hdeep := wreath_mem_next_of_commutator_shift hr hc
  rw [← lowerCentralSeries_map_eq_of_surjective f hf] at hdeep
  obtain ⟨d, hd, hd_image⟩ := hdeep
  let q (i : ℕ) : G →* FiniteCentralQuotient G i :=
    (completionProjection G i).comp (completionUnit G)
  have hq_central : q (n + 2) d ∈ Subgroup.center (FiniteCentralQuotient G (n + 2)) :=
    completionProjection_unit_mem_center (n + 1) hd
  refine ⟨b * d⁻¹, (lowerCentralSeries G n).mul_mem hb
    ((lowerCentralSeries G n).inv_mem (lowerCentralSeries_antitone (Nat.le_succ _) hd)), ?_, ?_, ?_⟩
  · rw [map_mul, map_inv, hd_image, mul_inv_cancel]
  · change q (n + 1) (b * d⁻¹) = q (n + 1) b
    have hqd : q (n + 1) d = 1 := (completionProjection_unit_eq_one_iff _ _).mpr hd
    rw [map_mul, map_inv, hqd, inv_one, mul_one]
  · intro y
    change q (n + 2) ⁅b * d⁻¹, y⁆ = q (n + 2) ⁅b, y⁆
    rw [map_commutatorElement, map_commutatorElement, map_mul, map_inv]
    exact commutator_mul_center_right _ _ _ ((Subgroup.center _).inv_mem hq_central)

/-- Earlier finite projections of a sequence of progressively deeper corrections stabilize. -/
theorem completionProjection_unit_stable_of_corrections (a : ℕ → G)
    (ha : ∀ n, a (n + 1) * (a n)⁻¹ ∈ lowerCentralSeries G n)
    {i j : ℕ} (h : i ≤ j) :
    completionProjection G i (completionUnit G (a j)) =
      completionProjection G i (completionUnit G (a i)) := by
  let q := (completionProjection G i).comp (completionUnit G)
  change q (a j) = q (a i)
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    apply Eq.trans _ ih
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul]
    exact (completionProjection_unit_eq_one_iff _ _).mpr (lowerCentralSeries_antitone hij (ha j))

/-- A sequence whose successive changes lie in progressively deeper finite terms determines
an element of the pronilpotent completion. -/
noncomputable def completionOfCorrections (a : ℕ → G)
    (ha : ∀ n, a (n + 1) * (a n)⁻¹ ∈ lowerCentralSeries G n) : Completion G :=
  ⟨fun n => completionProjection G n (completionUnit G (a n)), by
    intro i j h
    rw [completion_compatible G (completionUnit G (a j)) h,
      completionProjection_unit_stable_of_corrections a ha h]⟩

@[simp] theorem completionProjection_ofCorrections (a : ℕ → G)
    (ha : ∀ n, a (n + 1) * (a n)⁻¹ ∈ lowerCentralSeries G n) (n : ℕ) :
    completionProjection G n (completionOfCorrections a ha) =
      completionProjection G n (completionUnit G (a n)) := rfl

/-- A surface relation solved modulo successively deeper terms holds in the completion. -/
theorem completion_surface_relation_of_corrections (r s : ℕ → G) (x y : G)
    (hr : ∀ n, r (n + 1) * (r n)⁻¹ ∈ lowerCentralSeries G n)
    (hs : ∀ n, s (n + 1) * (s n)⁻¹ ∈ lowerCentralSeries G n)
    (hrel : ∀ n, ⁅r n, x⁆ * ⁅s n, y⁆ ∈ lowerCentralSeries G n) :
    ⁅completionOfCorrections r hr, completionUnit G x⁆ *
      ⁅completionOfCorrections s hs, completionUnit G y⁆ = 1 := by
  apply completion_ext G
  intro n
  rw [map_mul, map_commutatorElement, map_commutatorElement, map_one,
    completionProjection_ofCorrections, completionProjection_ofCorrections]
  let q := (completionProjection G n).comp (completionUnit G)
  change ⁅q (r n), q x⁆ * ⁅q (s n), q y⁆ = 1
  rw [← map_commutatorElement, ← map_commutatorElement, ← map_mul]
  exact (completionProjection_unit_eq_one_iff _ _).mpr (hrel n)

end HZFormalization
