import HZFormalization.OreCoordinateMaps

/-! # Ore denominators supported on proper coordinate sets -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization MulOpposite

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable (G : Type*) [Group G]
variable {I J : Type*}

/-- The group algebra map induced by a coordinate embedding. -/
def groupPowerGroupAlgebraMap (f : J ↪ I) :
    MonoidAlgebra ℚ (J → G) →ₐ[ℚ] MonoidAlgebra ℚ (I → G) :=
  MonoidAlgebra.mapDomainAlgHom ℚ ℚ (coordinateExtend f)

@[simp] theorem groupPowerGroupAlgebraMap_of (f : J ↪ I) (x : J → G) :
    groupPowerGroupAlgebraMap G f (MonoidAlgebra.of ℚ (J → G) x) =
      MonoidAlgebra.of ℚ (I → G) (coordinateExtend f x) := by
  simp only [groupPowerGroupAlgebraMap, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]

theorem groupPowerGroupAlgebraMap_injective (f : J ↪ I) :
    Function.Injective (groupPowerGroupAlgebraMap G f) :=
  MonoidAlgebra.mapDomain_injective (coordinateExtend_injective f)

private theorem commute_of_groupPowerGroupAlgebraMap (f : J ↪ I) (y : I → G)
    (hy : ∀ x : J → G, Commute y (coordinateExtend f x)) (s : MonoidAlgebra ℚ (J → G)) :
    Commute (MonoidAlgebra.of ℚ (I → G) y) (groupPowerGroupAlgebraMap G f s) := by
  induction s using MonoidAlgebra.induction_on with
  | hM x => simpa only [groupPowerGroupAlgebraMap_of] using (hy x).map (MonoidAlgebra.of ℚ (I → G))
  | hadd a b ha hb => simpa only [map_add] using ha.add_right hb
  | hsmul q a ha => simpa only [map_smul] using ha.smul_right q

/-- Clearing a denominator supported on a coordinate set can use a denominator on the same set. -/
theorem coordinate_left_ore [OreSet (MonoidAlgebra ℚ (J → G))⁰]
    (f : J ↪ I) (s : (MonoidAlgebra ℚ (J → G))⁰) (r : MonoidAlgebra ℚ (I → G)) :
    ∃ (t : (MonoidAlgebra ℚ (J → G))⁰) (v : MonoidAlgebra ℚ (I → G)),
      groupPowerGroupAlgebraMap G f t * r = v * groupPowerGroupAlgebraMap G f s := by
  classical
  let F := groupPowerGroupAlgebraMap G f
  induction r using MonoidAlgebra.induction_on with
  | hM x =>
    let a : J → G := x ∘ f
    let b : I → G := fun j => if j ∈ Set.range f then 1 else x j
    have hsplit : coordinateExtend f a * b = x := by
      funext j
      change coordinateExtend f a j * b j = x j
      by_cases hj : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hj
        rw [coordinateExtend_apply, show b (f i) = 1 from if_pos ⟨i, rfl⟩, mul_one]
        rfl
      · rw [coordinateExtend_apply_of_not_mem f a hj, show b j = x j from if_neg hj, one_mul]
    have hcomm (y : J → G) : Commute b (coordinateExtend f y) := by
      show b * coordinateExtend f y = coordinateExtend f y * b
      funext j
      change b j * coordinateExtend f y j = coordinateExtend f y j * b j
      by_cases hj : j ∈ Set.range f
      · rw [show b j = 1 from if_pos hj, one_mul, mul_one]
      · rw [coordinateExtend_apply_of_not_mem f y hj, one_mul, mul_one]
    let a' := MonoidAlgebra.of ℚ (J → G) a
    let b' := MonoidAlgebra.of ℚ (I → G) b
    have hsplit' : F a' * b' = MonoidAlgebra.of ℚ (I → G) x := by
      rw [show F a' = _ from groupPowerGroupAlgebraMap_of G f a, ← map_mul, hsplit]
    have hcomm' : Commute b' (F s) := commute_of_groupPowerGroupAlgebraMap G f b hcomm s
    let t := oreDenom a' s
    let v := oreNum a' s
    have hOre : (t : MonoidAlgebra ℚ (J → G)) * a' = v * s := ore_eq a' s
    refine ⟨t, F v * b', ?_⟩
    change F t * MonoidAlgebra.of ℚ (I → G) x = (F v * b') * F s
    rw [← hsplit', ← mul_assoc, ← map_mul F, hOre, map_mul F, mul_assoc, ← hcomm'.eq, mul_assoc]
  | hadd x y hx hy =>
    obtain ⟨u, v, hu⟩ := hx
    obtain ⟨t, w, ht⟩ := hy
    let a := oreDenom (u : MonoidAlgebra ℚ (J → G)) t
    let b := oreNum (u : MonoidAlgebra ℚ (J → G)) t
    have hcommon : F ((a * u : (MonoidAlgebra ℚ (J → G))⁰) : MonoidAlgebra ℚ (J → G)) =
        F (b * t) := congrArg F (ore_eq (u : MonoidAlgebra ℚ (J → G)) t)
    refine ⟨a * u, F a * v + F b * w, ?_⟩
    let U := ((a * u : (MonoidAlgebra ℚ (J → G))⁰) : MonoidAlgebra ℚ (J → G))
    change F U * (x + y) = (F a * v + F b * w) * F s
    have hx' : F U * x = F a * (F u * x) := by change F ((a : _) * u) * x = _; rw [map_mul, mul_assoc]
    have hy' : F U * y = F b * (F t * y) := by rw [hcommon, map_mul, mul_assoc]
    rw [mul_add, hx', hy', hu, ht, ← mul_assoc, ← mul_assoc, ← add_mul]
  | hsmul q x hx =>
    obtain ⟨t, v, h⟩ := hx
    refine ⟨t, q • v, ?_⟩
    rw [mul_smul_comm, h, smul_mul_assoc]

/-- The generating denominators are the nonzero elements of the proper-coordinate group algebras. -/
def properCoordinateDenominators (I : Type*) : Set (MonoidAlgebra ℚ (I → G)) :=
  {r | ∃ s : Set I, s ≠ Set.univ ∧ ∃ t : (MonoidAlgebra ℚ (s → G))⁰,
    groupPowerGroupAlgebraMap G (Function.Embedding.subtype (· ∈ s)) t = r}

/-- The multiplicative set of denominators in Lemma 6.8. -/
def partialCoordinateDenominators (I : Type*) : Submonoid (MonoidAlgebra ℚ (I → G)) :=
  Submonoid.closure (properCoordinateDenominators G I)

section AmbientDomain

variable (I : Type*) [NoZeroDivisors (MonoidAlgebra ℚ (I → G))]

private theorem coordinateGroupAlgebra_noZeroDivisors (J : Set I) :
    NoZeroDivisors (MonoidAlgebra ℚ (J → G)) :=
  let f := groupPowerGroupAlgebraMap G (Function.Embedding.subtype (· ∈ J))
  Function.Injective.noZeroDivisors f (groupPowerGroupAlgebraMap_injective G _) (map_zero f) (map_mul f)

theorem partialCoordinateDenominators_le_nonZeroDivisors_of_domain :
    partialCoordinateDenominators G I ≤ (MonoidAlgebra ℚ (I → G))⁰ := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨s, _, t, rfl⟩
  letI := coordinateGroupAlgebra_noZeroDivisors G I s
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  exact (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
    (groupPowerGroupAlgebraMap_injective G _ (h.trans (map_zero _).symm))

/-- Ore data on the proper coordinate algebras suffice to clear left denominators
in their multiplicative closure inside an ambient domain. -/
theorem partialCoordinateDenominators_leftOre_of_coordinateOre
    (hOre : ∀ J : Set I, J ≠ Set.univ → Nonempty (OreSet (MonoidAlgebra ℚ (J → G))⁰)) :
    Nonempty (OreSet (partialCoordinateDenominators G I)) := by
  apply OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro r s
  obtain ⟨s, hs⟩ := s
  change s ∈ Submonoid.closure (properCoordinateDenominators G I) at hs
  suffices ∀ x : MonoidAlgebra ℚ (I → G), ∃ (v : MonoidAlgebra ℚ (I → G))
    (t : partialCoordinateDenominators G I), t * x = v * s by exact this r
  induction hs using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨J, hJ, t, rfl⟩ := hs
    intro x
    letI := Classical.choice (hOre J hJ)
    let f : J ↪ I := Function.Embedding.subtype (· ∈ J)
    obtain ⟨u, v, h⟩ := coordinate_left_ore G f t x
    exact ⟨v, ⟨groupPowerGroupAlgebraMap G f u,
      Submonoid.subset_closure ⟨J, hJ, u, rfl⟩⟩, h⟩
  | one =>
    exact fun x => ⟨x, 1, by rw [Submonoid.coe_one, one_mul, mul_one]⟩
  | mul s₁ s₂ _ _ ih₁ ih₂ =>
    intro x
    obtain ⟨v, t, h⟩ := ih₂ x
    obtain ⟨w, u, h'⟩ := ih₁ v
    refine ⟨w, u * t, ?_⟩
    change (u.val * t.val) * x = w * (s₁ * s₂)
    rw [mul_assoc, h, ← mul_assoc, h', mul_assoc]

end AmbientDomain

private theorem groupAlgebraInversion_coordinate_apply (f : J ↪ I) (r : MonoidAlgebra ℚ (J → G)) :
    groupAlgebraInversion (I → G) (groupPowerGroupAlgebraMap G f r) =
      RingHom.op (groupPowerGroupAlgebraMap G f).toRingHom (groupAlgebraInversion (J → G) r) := by
  induction r using MonoidAlgebra.induction_on with
  | hM x =>
    rw [groupPowerGroupAlgebraMap_of, groupAlgebraInversion_of, groupAlgebraInversion_of]
    change op (MonoidAlgebra.of ℚ (I → G) (((coordinateExtend f) x)⁻¹)) =
      op (groupPowerGroupAlgebraMap G f (MonoidAlgebra.of ℚ (J → G) x⁻¹))
    rw [groupPowerGroupAlgebraMap_of]
    exact congrArg (fun y => op (MonoidAlgebra.of ℚ (I → G) y))
      ((coordinateExtend (G := G) f).map_inv x).symm
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul q a ha => simp only [map_rat_smul, ha]

section AmbientDomain

variable (I : Type*) [NoZeroDivisors (MonoidAlgebra ℚ (I → G))]

/-- Group inversion preserves the partial-coordinate multiplicative set. -/
theorem partialCoordinateDenominators_inversion_of_domain (r : MonoidAlgebra ℚ (I → G))
    (hr : r ∈ partialCoordinateDenominators G I) :
    unop (groupAlgebraInversion (I → G) r) ∈ partialCoordinateDenominators G I := by
  induction hr using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨J, hJ, t, rfl⟩ := hs
    letI := coordinateGroupAlgebra_noZeroDivisors G I J
    have ht : unop (groupAlgebraInversion (J → G) t) ≠ 0 := by
      intro h
      apply (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
      apply groupAlgebraInversion_injective (J → G)
      exact unop_injective (h.trans (congrArg unop (map_zero (groupAlgebraInversion (J → G)))).symm)
    rw [groupAlgebraInversion_coordinate_apply]
    exact Submonoid.subset_closure ⟨J, hJ, ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr ht⟩, rfl⟩
  | one => simpa only [map_one, unop_one] using (partialCoordinateDenominators G I).one_mem
  | mul a b _ _ ha hb =>
    rw [map_mul, unop_mul]
    exact (partialCoordinateDenominators G I).mul_mem hb ha

/-- The same coordinate hypotheses give the right Ore condition, by inversion. -/
theorem partialCoordinateDenominators_rightOre_of_coordinateOre
    (hOre : ∀ J : Set I, J ≠ Set.univ → Nonempty (OreSet (MonoidAlgebra ℚ (J → G))⁰)) :
    Nonempty (OreSet (partialCoordinateDenominators G I).op) := by
  letI := Classical.choice (partialCoordinateDenominators_leftOre_of_coordinateOre G I hOre)
  apply OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro r s
  let S := partialCoordinateDenominators G I
  let σ := fun x : MonoidAlgebra ℚ (I → G) => unop (groupAlgebraInversion (I → G) x)
  have hinv : Function.Involutive σ := groupAlgebraInversion_involutive (I → G)
  have hmul (x y : MonoidAlgebra ℚ (I → G)) : σ (x * y) = σ y * σ x := by
    simp only [σ, map_mul, unop_mul]
  let t : S := ⟨σ (unop s.val), partialCoordinateDenominators_inversion_of_domain G I _ s.property⟩
  let u := oreDenom (σ (unop r)) t
  let v := oreNum (σ (unop r)) t
  refine ⟨op (σ v), ⟨op (σ u.val), partialCoordinateDenominators_inversion_of_domain G I _ u.property⟩, ?_⟩
  have h := congrArg σ (ore_eq (σ (unop r)) t)
  change σ (u.val * σ (unop r)) = σ (v * σ (unop s.val)) at h
  simp only [hmul] at h
  rw [hinv (unop r), hinv (unop s.val)] at h
  exact unop_injective h

end AmbientDomain

/-- The Ore condition on nonzero denominators transfers along ring equivalences of domains. -/
theorem nonempty_oreSet_nonZeroDivisors_of_ringEquiv {R T : Type*}
    [Ring R] [Ring T] [Nontrivial R] [Nontrivial T] [NoZeroDivisors R] [NoZeroDivisors T]
    (e : R ≃+* T) (h : Nonempty (OreSet R⁰)) : Nonempty (OreSet T⁰) := by
  letI := Classical.choice h
  apply OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro r s
  let b : R⁰ := ⟨e.symm s.val, mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun h₀ => (mem_nonZeroDivisors_iff_ne_zero.mp s.property) (e.symm.injective
      (h₀.trans (map_zero e.symm).symm)))⟩
  let t := oreDenom (e.symm r) b
  have ht : e (t : R) ≠ 0 := fun h₀ => (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
    (e.injective (h₀.trans (map_zero e).symm))
  refine ⟨e (oreNum (e.symm r) b), ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr ht⟩, ?_⟩
  have hs := congrArg e (ore_eq (e.symm r) b)
  change e ((t : R) * e.symm r) = e (oreNum (e.symm r) b * e.symm s.val) at hs
  simpa only [map_mul, RingEquiv.apply_symm_apply] using hs

/-- Step 1 of Lemma 6.8 under its finite-power Ore hypotheses. Left Ore
conditions already give both sides here, because group inversion reverses products. -/
theorem partialCoordinateDenominators_twoSidedOre_of_powerOre (m : ℕ) (hm : 0 < m)
    (h : ∀ j : ℕ, 0 < j → j ≤ m →
      IsDomain (MonoidAlgebra ℚ (Fin j → G)) ∧
        Nonempty (OreSet (MonoidAlgebra ℚ (Fin j → G))⁰)) :
    Nonempty (OreSet (partialCoordinateDenominators G (Fin m))) ∧
      Nonempty (OreSet (partialCoordinateDenominators G (Fin m)).op) := by
  classical
  letI : IsDomain (MonoidAlgebra ℚ (Fin m → G)) := (h m hm le_rfl).1
  have hJ (J : Set (Fin m)) : Nonempty (OreSet (MonoidAlgebra ℚ (J → G))⁰) := by
    letI : Fintype J := Fintype.ofFinite J
    let j := Fintype.card J
    have hj : j ≤ m := by
      simpa only [j, Fintype.card_fin] using
        Fintype.card_le_of_injective (fun x : J => x.val) Subtype.val_injective
    by_cases h₀ : j = 0
    · letI : IsEmpty J := Fintype.card_eq_zero_iff.mp h₀
      letI : CommGroup (J → G) := { mul_comm := fun _ _ => Subsingleton.elim _ _ }
      exact ⟨OreLocalization.oreSetComm _⟩
    · letI : IsDomain (MonoidAlgebra ℚ (Fin j → G)) := (h j (Nat.pos_of_ne_zero h₀) hj).1
      letI := coordinateGroupAlgebra_noZeroDivisors G (Fin m) J
      let e : (Fin j → G) ≃* (J → G) :=
        { Equiv.arrowCongr (Fintype.equivFin J).symm (Equiv.refl G) with map_mul' := fun _ _ => rfl }
      exact nonempty_oreSet_nonZeroDivisors_of_ringEquiv (MonoidAlgebra.mapDomainRingEquiv ℚ e)
        (h j (Nat.pos_of_ne_zero h₀) hj).2
  exact ⟨partialCoordinateDenominators_leftOre_of_coordinateOre G (Fin m) (fun J _ => hJ J),
    partialCoordinateDenominators_rightOre_of_coordinateOre G (Fin m) (fun J _ => hJ J)⟩

variable [IsSolvable G] [UniqueProds G]

omit [IsSolvable G] in
theorem partialCoordinateDenominators_le_nonZeroDivisors (I : Type*) :
    partialCoordinateDenominators G I ≤ (MonoidAlgebra ℚ (I → G))⁰ :=
  partialCoordinateDenominators_le_nonZeroDivisors_of_domain G I

omit [IsSolvable G] in
theorem partialCoordinateDenominators_inversion (r : MonoidAlgebra ℚ (I → G))
    (hr : r ∈ partialCoordinateDenominators G I) :
    unop (groupAlgebraInversion (I → G) r) ∈ partialCoordinateDenominators G I :=
  partialCoordinateDenominators_inversion_of_domain G I r hr

/-- The left Ore condition for solvable unique-product groups. -/
theorem partialCoordinateDenominators_leftOre (I : Type*) :
    Nonempty (OreSet (partialCoordinateDenominators G I)) :=
  partialCoordinateDenominators_leftOre_of_coordinateOre G I (fun J _ => ⟨groupPowerOreSet G J⟩)

/-- The right Ore condition for solvable unique-product groups. -/
theorem partialCoordinateDenominators_rightOre (I : Type*) :
    Nonempty (OreSet (partialCoordinateDenominators G I).op) :=
  partialCoordinateDenominators_rightOre_of_coordinateOre G I (fun J _ => ⟨groupPowerOreSet G J⟩)

end
end HZFormalization
