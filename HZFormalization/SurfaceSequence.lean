import HZFormalization.SurfacePrescribed

/-! # Compatible finite approximations with prescribed lamp coefficients -/

namespace HZFormalization

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- If both elements are lamps, their quotient has the difference Laurent polynomial. -/
theorem wreath_mem_lowerCentralSeries_mul_inv_iff {a b : IntegralWreath}
    (ha : a.right = 1) (hb : b.right = 1) {n : ℕ} (hn : 0 < n) :
    a * b⁻¹ ∈ lowerCentralSeries IntegralWreath n ↔
      lampLaurent a.left.toAdd - lampLaurent b.left.toAdd ∈ wreathAugmentationIdeal ^ n := by
  rw [wreath_mem_lowerCentralSeries_iff hn]
  simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.mul_left,
    SemidirectProduct.inv_left, ha, hb, inv_one, map_one, MulAut.one_apply, mul_one, true_and]
  change lampLaurent (a.left.toAdd + -b.left.toAdd) ∈ wreathAugmentationIdeal ^ n ↔ _
  rw [← sub_eq_add_neg, map_sub]

private theorem mul_inv_mem_trans {P : Subgroup G} {a b c : G}
    (hab : a * b⁻¹ ∈ P) (hbc : b * c⁻¹ ∈ P) : a * c⁻¹ ∈ P := by
  have h : (a * b⁻¹) * (b * c⁻¹) = a * c⁻¹ := by group
  rw [← h]
  exact P.mul_mem hab hbc

/-- The approximation after degree `n + 1`. Its truncation is correct through that degree,
and its surface relation is correct one finite stage further. -/
structure SurfaceApproximation (f : G →* IntegralWreath) (x y : G) (n : ℕ) where
  first : G
  second : G
  truncation : LaurentPolynomial ℤ
  firstLamp : (f first).right = 1
  secondKernel : f second = 1
  relation : ⁅first, x⁆ * ⁅second, y⁆ ∈ lowerCentralSeries G (n + 3)
  lampError : lampLaurent (f first).left.toAdd - truncation ∈ wreathAugmentationIdeal ^ (n + 2)

namespace SurfaceApproximation

variable {f : G →* IntegralWreath} {x y : G}

/-- At degree one the trivial pair gives zero truncation. -/
noncomputable def initial : SurfaceApproximation f x y 0 where
  first := 1
  second := 1
  truncation := 0
  firstLamp := by simp
  secondKernel := by simp
  relation := by simp
  lampError := by
    rw [map_one, SemidirectProduct.one_left]
    change lampLaurent (0 : Lamps) - 0 ∈ _
    simp

/-- One refinement preserves the earlier classes and appends one integer coefficient.
At an even degree this coefficient has the specified value. -/
structure Advance {n : ℕ} (A : SurfaceApproximation f x y n) (c : ℤ)
    (B : SurfaceApproximation f x y (n + 1)) : Prop where
  firstDifference : B.first * A.first⁻¹ ∈ lowerCentralSeries G (n + 2)
  secondDifference : B.second * A.second⁻¹ ∈ lowerCentralSeries G (n + 2)
  coefficient : ∃ a : ℤ, B.truncation = A.truncation +
    wreathAugmentGenerator ^ (n + 2) * LaurentPolynomial.C a ∧ (Even (n + 2) → a = c)

/-- Perform the ordinary surface correction and then prescribe the lamp coefficient at an even
degree. At an odd degree retain the coefficient from the ordinary correction. -/
theorem exists_advance (hf : Function.Surjective f) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hx : f x = wreathLamp) (hy : f y = wreathShift)
    {n : ℕ} (A : SurfaceApproximation f x y n) (c : ℤ) :
    ∃ B : SurfaceApproximation f x y (n + 1), Advance A c B := by
  let d := n + 2
  have hdpos : 0 < d := by dsimp [d]; omega
  obtain ⟨r, s, hrr, hss, hr, hs, hrel⟩ := surface_relation_correct_next f hf hgen hx hy
    A.firstLamp A.secondKernel hdpos A.relation
  have hwr := lowerCentralSeries.map f d (Subgroup.mem_map_of_mem f hrr)
  rw [map_mul, map_inv] at hwr
  have hdiff := (wreath_mem_lowerCentralSeries_mul_inv_iff hr A.firstLamp hdpos).mp hwr
  have hP : lampLaurent (f r).left.toAdd - A.truncation ∈ wreathAugmentationIdeal ^ d := by
    simpa only [sub_add_sub_cancel] using (wreathAugmentationIdeal ^ d).add_mem hdiff A.lampError
  by_cases he : Even d
  · obtain ⟨k, hk⟩ := he
    have hd : d = 2 * k := by omega
    have hP' : lampLaurent (f r).left.toAdd - A.truncation ∈ wreathAugmentationIdeal ^ (2 * k) :=
      hd ▸ hP
    have hrel' : ⁅r, x⁆ * ⁅s, y⁆ ∈ lowerCentralSeries G (2 * k + 2) := hd ▸ hrel
    obtain ⟨r', s', hrr', hss', hrel'', hr', hs', hLamp⟩ :=
      surface_relation_prescribe_even f hx hy hr k c A.truncation hP' hrel'
    rw [← hd] at hrr' hss' hrel'' hLamp
    refine ⟨{ first := r'
              second := s'
              truncation := A.truncation + wreathAugmentGenerator ^ d * LaurentPolynomial.C c
              firstLamp := hr'
              secondKernel := hs'.trans hs
              relation := hrel''
              lampError := hLamp },
      mul_inv_mem_trans hrr' hrr, mul_inv_mem_trans hss' hss, ⟨c, rfl, fun _ => rfl⟩⟩
  · obtain ⟨a, ha, _⟩ := existsUnique_wreath_lamp_leading_coefficient hP
    refine ⟨{ first := r
              second := s
              truncation := A.truncation + wreathAugmentGenerator ^ d * LaurentPolynomial.C a
              firstLamp := hr
              secondKernel := hs
              relation := hrel
              lampError := by simpa only [sub_sub] using ha },
      hrr, hss, ⟨a, rfl, fun hEven => False.elim (he hEven)⟩⟩

/-- Recursively choose a compatible approximation for each prescribed even coefficient. -/
noncomputable def sequence (hf : Function.Surjective f) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hx : f x = wreathLamp) (hy : f y = wreathShift) (c : ℕ → ℤ) :
    (n : ℕ) → SurfaceApproximation f x y n
  | 0 => initial
  | n + 1 => Classical.choose (exists_advance hf hgen hx hy (sequence hf hgen hx hy c n) (c (n + 2)))

theorem sequence_advance (hf : Function.Surjective f) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hx : f x = wreathLamp) (hy : f y = wreathShift) (c : ℕ → ℤ) (n : ℕ) :
    Advance (sequence hf hgen hx hy c n) (c (n + 2)) (sequence hf hgen hx hy c (n + 1)) :=
  Classical.choose_spec (exists_advance hf hgen hx hy (sequence hf hgen hx hy c n) (c (n + 2)))

end SurfaceApproximation

/-- The recursive family produces an exact surface relation in the pronilpotent completion.
The second element has trivial completed lamp image, and the finite projections retain the
chosen approximations and their prescribed even coefficients. -/
theorem exists_surface_completion_prescribed (f : G →* IntegralWreath) (hf : Function.Surjective f)
    {x y : G} (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hx : f x = wreathLamp) (hy : f y = wreathShift) (c : ℕ → ℤ) :
    ∃ (A : (n : ℕ) → SurfaceApproximation f x y n) (r s : Completion G),
      (∀ n, SurfaceApproximation.Advance (A n) (c (n + 2)) (A (n + 1))) ∧
      ⁅r, completionUnit G x⁆ * ⁅s, completionUnit G y⁆ = 1 ∧ completionMap f s = 1 ∧
      ∀ n, completionProjection G n r = completionProjection G n (completionUnit G (A (n - 2)).first) ∧
        completionProjection G n s = completionProjection G n (completionUnit G (A (n - 2)).second) := by
  let A := SurfaceApproximation.sequence hf hgen hx hy c
  have hstep (n : ℕ) : SurfaceApproximation.Advance (A n) (c (n + 2)) (A (n + 1)) :=
    SurfaceApproximation.sequence_advance hf hgen hx hy c n
  let a (n : ℕ) := (A (n - 2)).first
  let b (n : ℕ) := (A (n - 2)).second
  have ha (n : ℕ) : a (n + 1) * (a n)⁻¹ ∈ lowerCentralSeries G n := by
    cases n with
    | zero => simp [a]
    | succ n =>
      cases n with
      | zero => simp [a]
      | succ n => exact (hstep n).firstDifference
  have hb (n : ℕ) : b (n + 1) * (b n)⁻¹ ∈ lowerCentralSeries G n := by
    cases n with
    | zero => simp [b]
    | succ n =>
      cases n with
      | zero => simp [b]
      | succ n => exact (hstep n).secondDifference
  have hrel (n : ℕ) : ⁅a n, x⁆ * ⁅b n, y⁆ ∈ lowerCentralSeries G n :=
    lowerCentralSeries_antitone (by omega : n ≤ (n - 2) + 3) (A (n - 2)).relation
  refine ⟨A, completionOfCorrections a ha, completionOfCorrections b hb, hstep,
    completion_surface_relation_of_corrections a b x y ha hb hrel, ?_, fun _ => ⟨rfl, rfl⟩⟩
  apply completion_ext IntegralWreath
  intro n
  rw [completionProjection_map, completionProjection_ofCorrections, ← completionProjection_map,
    completionMap_unit]
  change completionProjection IntegralWreath n (completionUnit IntegralWreath (f (A (n - 2)).second)) = _
  rw [(A (n - 2)).secondKernel, map_one]

end HZFormalization
