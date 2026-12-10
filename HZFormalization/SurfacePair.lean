import HZFormalization.SurfaceRelation

/-! # Commutator-pair decompositions in finite lower central quotients -/

namespace HZFormalization

open scoped commutatorElement

theorem commutator_mul_left_of_central {G : Type*} [Group G] (a b g : G)
    (hb : ⁅b, g⁆ ∈ Subgroup.center G) : ⁅a * b, g⁆ = ⁅a, g⁆ * ⁅b, g⁆ := by
  have hcomm := Subgroup.mem_center_iff.mp hb a
  calc
    ⁅a * b, g⁆ = a * ⁅b, g⁆ * a⁻¹ * ⁅a, g⁆ := by
      simp only [commutatorElement_def]
      group
    _ = ⁅b, g⁆ * ⁅a, g⁆ := by rw [hcomm, mul_inv_cancel_right]
    _ = ⁅a, g⁆ * ⁅b, g⁆ := (Subgroup.mem_center_iff.mp hb _).symm

private theorem commutator_mul_right_of_central {G : Type*} [Group G] (a b c : G)
    (hc : ⁅a, c⁆ ∈ Subgroup.center G) : ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  have hcomm := Subgroup.mem_center_iff.mp hc b
  calc
    ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by
      simp only [commutatorElement_def]
      group
    _ = ⁅a, b⁆ * ⁅a, c⁆ := by rw [hcomm, mul_inv_cancel_right]

/-- For a two-generated group, every element of a positive finite lower central term is a
pair of commutators modulo the next term. The left entries lie one stage earlier. -/
theorem exists_commutator_pair_mod_next {G : Type*} [Group G] (n : ℕ) (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤) {z : G}
    (hz : z ∈ lowerCentralSeries G (n + 1)) :
    ∃ a b : G, a ∈ lowerCentralSeries G n ∧ b ∈ lowerCentralSeries G n ∧
      completionProjection G (n + 2) (completionUnit G z) =
        completionProjection G (n + 2) (completionUnit G (⁅a, x⁆ * ⁅b, y⁆)) := by
  let Q := FiniteCentralQuotient G (n + 2)
  let q : G →* Q := (completionProjection G (n + 2)).comp (completionUnit G)
  let N := lowerCentralSeries G n
  let p : N →* Q := q.comp N.subtype
  have hcentral (a : N) (b : G) : ⁅p a, q b⁆ ∈ Subgroup.center Q := by
    change ⁅q (a : G), q b⁆ ∈ Subgroup.center Q
    rw [← map_commutatorElement]
    exact completionProjection_unit_mem_center (n + 1)
      (Subgroup.commutator_mem_commutator a.property (Subgroup.mem_top b))
  let right (b : G) : N →* Q :=
    { toFun a := ⁅p a, q b⁆
      map_one' := by simp
      map_mul' := by
        intro a a'
        change ⁅p (a * a'), q b⁆ = ⁅p a, q b⁆ * ⁅p a', q b⁆
        rw [map_mul, commutator_mul_left_of_central _ _ _ (hcentral a' b)] }
  let pair : N × N →* Q :=
    { toFun a := right x a.1 * right y a.2
      map_one' := by
        change right x 1 * right y 1 = 1
        simp
      map_mul' := by
        intro a b
        change right x (a.1 * b.1) * right y (a.2 * b.2) =
          (right x a.1 * right y a.2) * (right x b.1 * right y b.2)
        rw [map_mul, map_mul]
        have hcomm : right y a.2 * right x b.1 = right x b.1 * right y a.2 :=
          Subgroup.mem_center_iff.mp (hcentral b.1 x) _
        calc
          _ = right x a.1 * ((right x b.1 * right y a.2) * right y b.2) := by simp [mul_assoc]
          _ = _ := by rw [← hcomm]; simp [mul_assoc] }
  have hcontain : lowerCentralSeries G (n + 1) ≤ pair.range.comap q := by
    change ⁅N, (⊤ : Subgroup G)⁆ ≤ pair.range.comap q
    apply Subgroup.commutator_le.mpr
    intro a ha b _
    let a' : N := ⟨a, ha⟩
    let left : G →* Q :=
      { toFun g := ⁅p a', q g⁆
        map_one' := by simp
        map_mul' := by
          intro g g'
          rw [map_mul, commutator_mul_right_of_central _ _ _ (hcentral a' g')] }
    have hclosure : Subgroup.closure ({x, y} : Set G) ≤ pair.range.comap left := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      rcases Set.mem_insert_iff.mp hg with hx | hg
      · subst g
        refine ⟨(a', 1), ?_⟩
        change right x a' * right y 1 = right x a'
        rw [map_one, mul_one]
      · have hg' : g = y := Set.mem_singleton_iff.mp hg
        subst g
        refine ⟨(1, a'), ?_⟩
        change right x 1 * right y a' = right y a'
        rw [map_one, one_mul]
    rw [hgen] at hclosure
    have hmem : left b ∈ pair.range := hclosure (Subgroup.mem_top b)
    change q ⁅a, b⁆ ∈ pair.range
    rwa [map_commutatorElement]
  obtain ⟨⟨a, b⟩, hab⟩ := hcontain hz
  refine ⟨a, b, a.property, b.property, ?_⟩
  change q z = q (⁅(a : G), x⁆ * ⁅(b : G), y⁆)
  rw [map_mul, map_commutatorElement, map_commutatorElement]
  exact hab.symm

private theorem commutator_mul_inv_left_of_central {G : Type*} [Group G] (r a x : G)
    (ha : ⁅a, x⁆ ∈ Subgroup.center G) : ⁅r * a⁻¹, x⁆ = ⁅r, x⁆ * ⁅a, x⁆⁻¹ := by
  have hainv := (Subgroup.center G).inv_mem ha
  have h : ⁅a⁻¹, x⁆ = ⁅a, x⁆⁻¹ := by
    calc
      ⁅a⁻¹, x⁆ = a⁻¹ * ⁅a, x⁆⁻¹ * a := by
        simp only [commutatorElement_def]
        group
      _ = ⁅a, x⁆⁻¹ := by
        rw [Subgroup.mem_center_iff.mp hainv a⁻¹, inv_mul_cancel_right]
  exact (commutator_mul_left_of_central r a⁻¹ x (h.symm ▸ hainv)).trans (congrArg _ h)

theorem wreath_commute_lamps {a b : IntegralWreath} (ha : a.right = 1)
    (hb : b.right = 1) : a * b = b * a := by
  ext <;> simp [ha, hb, mul_comm]

/-- The unprescribed surface-relation correction step. It advances the relation one stage,
preserves the previous classes, and keeps the second entry in the kernel of the lamp map. -/
theorem surface_relation_correct_next {G : Type*} [Group G] (f : G →* IntegralWreath)
    (hf : Function.Surjective f) {x y r s : G} (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hx : f x = wreathLamp) (hy : f y = wreathShift) (hr : (f r).right = 1) (hs : f s = 1)
    {n : ℕ} (hn : 0 < n) (hrel : ⁅r, x⁆ * ⁅s, y⁆ ∈ lowerCentralSeries G (n + 1)) :
    ∃ r' s', r' * r⁻¹ ∈ lowerCentralSeries G n ∧ s' * s⁻¹ ∈ lowerCentralSeries G n ∧
      (f r').right = 1 ∧ f s' = 1 ∧ ⁅r', x⁆ * ⁅s', y⁆ ∈ lowerCentralSeries G (n + 2) := by
  obtain ⟨a, b, ha, hb, hdec⟩ := exists_commutator_pair_mod_next n x y hgen hrel
  have ha_lamp : (f a).right = 1 := ((wreath_mem_lowerCentralSeries_iff hn _).mp
    (lowerCentralSeries.map f n (Subgroup.mem_map_of_mem f ha))).1
  have hcomm_a : ⁅f a, wreathLamp⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (wreath_commute_lamps ha_lamp rfl)
  have hcomm_r : ⁅f r, wreathLamp⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (wreath_commute_lamps hr rfl)
  have hrel_image : f (⁅r, x⁆ * ⁅s, y⁆) = 1 := by
    simp [map_commutatorElement, hx, hs, hcomm_r]
  have hdec_image : f (⁅a, x⁆ * ⁅b, y⁆) = ⁅f b, wreathShift⁆ := by
    simp [map_commutatorElement, hx, hy, hcomm_a]
  have hdec_map := congrArg (quotientMap f (↑(n + 2 + 1) : Ordinal.{0})) hdec
  simp only [← completionProjection_map, completionMap_unit, hrel_image, hdec_image, map_one] at hdec_map
  have hdeep : ⁅f b, wreathShift⁆ ∈ lowerCentralSeries IntegralWreath (n + 2) :=
    (completionProjection_unit_eq_one_iff _ _).mp hdec_map.symm
  obtain ⟨b', hb', hb'_image, _, hb'_comm⟩ := exists_wreath_kernel_correction f hf hn hb hdeep
  let Q := FiniteCentralQuotient G (n + 2)
  let q : G →* Q := (completionProjection G (n + 2)).comp (completionUnit G)
  have hcentral (c g : G) (hc : c ∈ lowerCentralSeries G n) :
      ⁅q c, q g⁆ ∈ Subgroup.center Q := by
    rw [← map_commutatorElement]
    exact completionProjection_unit_mem_center (n + 1)
      (Subgroup.commutator_mem_commutator hc (Subgroup.mem_top g))
  have hdec_q : ⁅q r, q x⁆ * ⁅q s, q y⁆ = ⁅q a, q x⁆ * ⁅q b', q y⁆ := by
    change q (⁅r, x⁆ * ⁅s, y⁆) = q (⁅a, x⁆ * ⁅b, y⁆) at hdec
    have hb'_comm' : q ⁅b', y⁆ = q ⁅b, y⁆ := hb'_comm y
    simp only [map_mul, map_commutatorElement] at hdec
    rw [map_commutatorElement, map_commutatorElement] at hb'_comm'
    rw [hdec, hb'_comm']
  have hnormal : (lowerCentralSeries G n).Normal := inferInstance
  refine ⟨r * a⁻¹, s * b'⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · exact hnormal.conj_mem _ ((lowerCentralSeries G n).inv_mem ha) r
  · exact hnormal.conj_mem _ ((lowerCentralSeries G n).inv_mem hb') s
  · simp [hr, ha_lamp]
  · simp [hs, hb'_image]
  · apply (completionProjection_unit_eq_one_iff _ _).mp
    change q (⁅r * a⁻¹, x⁆ * ⁅s * b'⁻¹, y⁆) = 1
    simp only [map_mul, map_inv, map_commutatorElement]
    rw [commutator_mul_inv_left_of_central _ _ _ (hcentral a x ha),
      commutator_mul_inv_left_of_central _ _ _ (hcentral b' y hb')]
    let A := ⁅q a, q x⁆
    let B := ⁅q b', q y⁆
    let R := ⁅q r, q x⁆
    let S := ⁅q s, q y⁆
    change (R * A⁻¹) * (S * B⁻¹) = 1
    have hAinv : A⁻¹ ∈ Subgroup.center Q := (Subgroup.center Q).inv_mem (hcentral a x ha)
    change R * S = A * B at hdec_q
    calc
      (R * A⁻¹) * (S * B⁻¹) = (R * S) * (A⁻¹ * B⁻¹) := by
        simp only [mul_assoc]
        rw [← mul_assoc A⁻¹, ← Subgroup.mem_center_iff.mp hAinv S, mul_assoc]
      _ = (A * B) * (A⁻¹ * B⁻¹) := by rw [hdec_q]
      _ = 1 := by
        simp only [mul_assoc]
        rw [← mul_assoc B, Subgroup.mem_center_iff.mp hAinv B]
        group

end HZFormalization
