import HZFormalization.SurfaceEngel

/-! # Prescribing an even lamp coefficient without changing the surface relation -/

namespace HZFormalization

open scoped commutatorElement

private theorem commutator_zpow_left_of_central {G : Type*} [Group G] (a b : G) (e : ℤ)
    (hc : ⁅a, b⁆ ∈ Subgroup.center G) : ⁅a ^ e, b⁆ = ⁅a, b⁆ ^ e := by
  let c := ⁅a, b⁆
  have hba : (MulAut.conj b) a = c⁻¹ * a := by
    simp only [c, MulAut.conj_apply, commutatorElement_def]
    group
  have hcomm : Commute c⁻¹ a := (Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hc) a).symm
  have hpow : (MulAut.conj b) (a ^ e) = (c ^ e)⁻¹ * a ^ e := by
    rw [map_zpow, hba, hcomm.mul_zpow, inv_zpow]
  calc
    ⁅a ^ e, b⁆ = a ^ e * ((MulAut.conj b) (a ^ e))⁻¹ := by
      simp only [MulAut.conj_apply, commutatorElement_def]
      group
    _ = _ := by rw [hpow, mul_inv_rev, inv_inv, mul_inv_cancel_left]

private theorem commutator_mul_zpow_left_of_central {G : Type*} [Group G]
    (r a b : G) (e : ℤ) (h : ⁅a, b⁆ ∈ Subgroup.center G) :
    ⁅r * a ^ e, b⁆ = ⁅r, b⁆ * ⁅a, b⁆ ^ e := by
  have he : ⁅a ^ e, b⁆ ∈ Subgroup.center G := by
    rw [commutator_zpow_left_of_central _ _ _ h]
    exact (Subgroup.center G).zpow_mem h e
  rw [commutator_mul_left_of_central _ _ _ he, commutator_zpow_left_of_central _ _ _ h]

/-- Adding an Engel power and the opposite alternating correction preserves the relation in the
next quotient and changes the lamp coefficient by the specified integer at the even degree. -/
theorem surface_relation_adjust_even {G : Type*} [Group G] (f : G →* IntegralWreath)
    {x y r s : G} (hx : f x = wreathLamp) (hy : f y = wreathShift) (hr : (f r).right = 1)
    (n : ℕ) (e : ℤ) (hrel : ⁅r, x⁆ * ⁅s, y⁆ ∈ lowerCentralSeries G (2 * n + 2)) :
    let r' := r * rightEngel x y (2 * n) ^ e
    let s' := s * rightEngelCorrection x y n ^ (-e)
    r' * r⁻¹ ∈ lowerCentralSeries G (2 * n) ∧ s' * s⁻¹ ∈ lowerCentralSeries G (2 * n) ∧
      ⁅r', x⁆ * ⁅s', y⁆ ∈ lowerCentralSeries G (2 * n + 2) ∧
      (f r').right = 1 ∧ f s' = f s ∧
      lampLaurent (f r').left.toAdd = lampLaurent (f r).left.toAdd + e • wreathAugmentGenerator ^ (2 * n) := by
  let u := rightEngel x y (2 * n)
  let v := rightEngelCorrection x y n
  have hu : u ∈ lowerCentralSeries G (2 * n) := rightEngel_mem_lowerCentralSeries _ _ _
  have hv : v ∈ lowerCentralSeries G (2 * n) := rightEngelCorrection_mem_lowerCentralSeries _ _ _
  have hnormal : (lowerCentralSeries G (2 * n)).Normal := inferInstance
  have hfu : f u = rightEngel wreathLamp wreathShift (2 * n) := by simp [u, hx, hy]
  have hfv : f v = 1 := map_rightEngelCorrection_eq_one f hx hy n
  have hfu_right : (f u).right = 1 := by rw [hfu, wreath_rightEngel_right]
  have hfu_inl : f u = SemidirectProduct.inl (f u).left := SemidirectProduct.ext rfl hfu_right
  have hfr'_map : f (r * u ^ e) = f r * SemidirectProduct.inl ((f u).left ^ e) := by
    calc
      _ = f r * (f u) ^ e := by rw [map_mul, map_zpow]
      _ = f r * (SemidirectProduct.inl (φ := lampShift) (f u).left) ^ e :=
        congrArg (fun a : IntegralWreath => f r * a ^ e) hfu_inl
      _ = _ := by rw [map_zpow]
  refine ⟨hnormal.conj_mem _ ((lowerCentralSeries G (2 * n)).zpow_mem hu e) r,
    hnormal.conj_mem _ ((lowerCentralSeries G (2 * n)).zpow_mem hv (-e)) s, ?_, ?_, ?_, ?_⟩
  · let Q := FiniteCentralQuotient G (2 * n + 2)
    let q : G →* Q := (completionProjection G (2 * n + 2)).comp (completionUnit G)
    have hcentral (g b : G) (hg : g ∈ lowerCentralSeries G (2 * n)) :
        ⁅q g, q b⁆ ∈ Subgroup.center Q := by
      rw [← map_commutatorElement]
      exact completionProjection_unit_mem_center (2 * n + 1)
        (Subgroup.commutator_mem_commutator hg (Subgroup.mem_top b))
    have hEq : q ⁅u, x⁆ = q ⁅v, y⁆ := finiteQuotient_rightEngel_even_identity x y n
    have hOld : q (⁅r, x⁆ * ⁅s, y⁆) = 1 := (completionProjection_unit_eq_one_iff _ _).mpr hrel
    apply (completionProjection_unit_eq_one_iff _ _).mp
    change q (⁅r * u ^ e, x⁆ * ⁅s * v ^ (-e), y⁆) = 1
    simp only [map_mul, map_commutatorElement, map_zpow] at hEq hOld ⊢
    rw [commutator_mul_zpow_left_of_central _ _ _ _ (hcentral u x hu),
      commutator_mul_zpow_left_of_central _ _ _ _ (hcentral v y hv), ← hEq, zpow_neg]
    let R := ⁅q r, q x⁆
    let S := ⁅q s, q y⁆
    let A := ⁅q u, q x⁆ ^ e
    have hA := (Subgroup.center Q).zpow_mem (hcentral u x hu) e
    change (R * A) * (S * A⁻¹) = 1
    calc
      _ = R * S := by
        simp only [mul_assoc]
        rw [← mul_assoc A, ← Subgroup.mem_center_iff.mp hA S, mul_assoc]
        change R * (S * (A * A⁻¹)) = R * S
        simp
      _ = 1 := hOld
  · change (f (r * u ^ e)).right = 1
    rw [hfr'_map, SemidirectProduct.mul_right, SemidirectProduct.right_inl, hr, mul_one]
  · change f (s * v ^ (-e)) = f s
    simp [hfv]
  · change lampLaurent (f (r * u ^ e)).left.toAdd = _
    rw [hfr'_map, SemidirectProduct.mul_left, SemidirectProduct.left_inl, hr, map_one,
      MulAut.one_apply]
    change lampLaurent ((f r).left.toAdd + e • (f u).left.toAdd) = _
    rw [map_add, map_zsmul, hfu, wreath_rightEngel_lampLaurent,
      (even_two_mul n).neg_pow]

/-- Prescribe the next even coefficient relative to a previously chosen Laurent truncation. -/
theorem surface_relation_prescribe_even {G : Type*} [Group G] (f : G →* IntegralWreath)
    {x y r s : G} (hx : f x = wreathLamp) (hy : f y = wreathShift) (hr : (f r).right = 1)
    (n : ℕ) (c : ℤ) (P : LaurentPolynomial ℤ)
    (hP : lampLaurent (f r).left.toAdd - P ∈ wreathAugmentationIdeal ^ (2 * n))
    (hrel : ⁅r, x⁆ * ⁅s, y⁆ ∈ lowerCentralSeries G (2 * n + 2)) :
    ∃ r' s' : G,
      r' * r⁻¹ ∈ lowerCentralSeries G (2 * n) ∧ s' * s⁻¹ ∈ lowerCentralSeries G (2 * n) ∧
      ⁅r', x⁆ * ⁅s', y⁆ ∈ lowerCentralSeries G (2 * n + 2) ∧
      (f r').right = 1 ∧ f s' = f s ∧
      lampLaurent (f r').left.toAdd - (P + wreathAugmentGenerator ^ (2 * n) * LaurentPolynomial.C c)
        ∈ wreathAugmentationIdeal ^ (2 * n + 1) := by
  obtain ⟨a, ha, _⟩ := existsUnique_wreath_lamp_leading_coefficient hP
  let e := c - a
  let r' := r * rightEngel x y (2 * n) ^ e
  let s' := s * rightEngelCorrection x y n ^ (-e)
  obtain ⟨hrr', hss', hrel', hr', hs', hlamp⟩ := surface_relation_adjust_even f hx hy hr n e hrel
  refine ⟨r', s', hrr', hss', hrel', hr', hs', ?_⟩
  change lampLaurent (f r').left.toAdd = _ at hlamp
  rw [hlamp]
  have hscalar : e • wreathAugmentGenerator ^ (2 * n) =
      wreathAugmentGenerator ^ (2 * n) * LaurentPolynomial.C e := by
    have hC : LaurentPolynomial.C e = (e : LaurentPolynomial ℤ) := by
      exact map_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) e
    rw [hC, zsmul_eq_mul, mul_comm]
  rw [hscalar, show LaurentPolynomial.C e = LaurentPolynomial.C c - LaurentPolynomial.C a
    from map_sub LaurentPolynomial.C c a]
  convert ha using 1
  ring

end HZFormalization
