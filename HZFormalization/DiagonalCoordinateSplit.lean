import HZFormalization.OreCoordinateMaps

/-! # Diagonal and proper-coordinate translations of a group power -/

namespace HZFormalization

noncomputable section

variable {G I J : Type*} [Group G]

/-- The coordinates outside both a chosen subset and its marked missing coordinate. -/
abbrev DiagonalCoordinateRemainder (f : J ↪ I) (i : I) :=
  {j : I // j ≠ i ∧ j ∉ Set.range f}

private def diagonalCoordinateDecode (f : J ↪ I) (i : I)
    (q : (G × (DiagonalCoordinateRemainder f i → G)) × (J → G)) (j : I) : G := by
  classical
  exact if hj : j = i then q.1.1
    else if hf : j ∈ Set.range f then q.1.1 * coordinateExtend f q.2 j
    else q.1.1 * q.1.2 ⟨j, hj, hf⟩

private theorem diagonalCoordinateDecode_marked (f : J ↪ I) (i : I)
    (q : (G × (DiagonalCoordinateRemainder f i → G)) × (J → G)) :
    diagonalCoordinateDecode f i q i = q.1.1 := by
  simp [diagonalCoordinateDecode]

private theorem diagonalCoordinateDecode_supported (f : J ↪ I) (i : I) (hi : i ∉ Set.range f)
    (q : (G × (DiagonalCoordinateRemainder f i → G)) × (J → G)) (j : J) :
    diagonalCoordinateDecode f i q (f j) = q.1.1 * q.2 j := by
  have hji : f j ≠ i := fun h => hi ⟨j, h⟩
  simp [diagonalCoordinateDecode, hji]

private theorem diagonalCoordinateDecode_remainder (f : J ↪ I) (i : I)
    (q : (G × (DiagonalCoordinateRemainder f i → G)) × (J → G)) (j : DiagonalCoordinateRemainder f i) :
    diagonalCoordinateDecode f i q j.val = q.1.1 * q.1.2 j := by
  simp [diagonalCoordinateDecode, j.property.1, j.property.2]

/-- Split a tuple into its marked value, the normalized remaining coordinates, and the normalized
chosen coordinates. Left diagonal translations and right chosen translations act on separate factors. -/
def diagonalCoordinateSplit (f : J ↪ I) (i : I) (hi : i ∉ Set.range f) :
    (I → G) ≃ (G × (DiagonalCoordinateRemainder f i → G)) × (J → G) where
  toFun x := ((x i, fun j => (x i)⁻¹ * x j.val), fun j => (x i)⁻¹ * x (f j))
  invFun := diagonalCoordinateDecode f i
  left_inv x := by
    funext j
    by_cases hj : j = i
    · subst j
      exact diagonalCoordinateDecode_marked f i _
    by_cases hf : j ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hf
      rw [diagonalCoordinateDecode_supported f i hi]
      exact mul_inv_cancel_left _ _
    · rw [show j = (⟨j, hj, hf⟩ : DiagonalCoordinateRemainder f i).val from rfl,
        diagonalCoordinateDecode_remainder]
      exact mul_inv_cancel_left _ _
  right_inv q := by
    apply Prod.ext
    · apply Prod.ext
      · exact diagonalCoordinateDecode_marked f i _
      · funext j
        change (diagonalCoordinateDecode f i q i)⁻¹ * diagonalCoordinateDecode f i q j.val = q.1.2 j
        rw [diagonalCoordinateDecode_marked, diagonalCoordinateDecode_remainder, inv_mul_cancel_left]
    · funext j
      change (diagonalCoordinateDecode f i q i)⁻¹ * diagonalCoordinateDecode f i q (f j) = q.2 j
      rw [diagonalCoordinateDecode_marked, diagonalCoordinateDecode_supported f i hi, inv_mul_cancel_left]

theorem diagonalCoordinateSplit_left (f : J ↪ I) (i : I) (hi : i ∉ Set.range f) (g : G) (x : I → G) :
    diagonalCoordinateSplit f i hi ((fun _ => g) * x) =
      ((g * (diagonalCoordinateSplit f i hi x).1.1, (diagonalCoordinateSplit f i hi x).1.2),
        (diagonalCoordinateSplit f i hi x).2) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext j
      change (g * x i)⁻¹ * (g * x j.val) = (x i)⁻¹ * x j.val
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · funext j
    change (g * x i)⁻¹ * (g * x (f j)) = (x i)⁻¹ * x (f j)
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem diagonalCoordinateSplit_right (f : J ↪ I) (i : I) (hi : i ∉ Set.range f)
    (a : J → G) (x : I → G) :
    diagonalCoordinateSplit f i hi (x * coordinateExtend f a) =
      ((diagonalCoordinateSplit f i hi x).1, (diagonalCoordinateSplit f i hi x).2 * a) := by
  have he : coordinateExtend f a i = 1 := coordinateExtend_apply_of_not_mem f a hi
  apply Prod.ext
  · apply Prod.ext
    · change x i * coordinateExtend f a i = x i
      rw [he, mul_one]
    · funext j
      change (x i * coordinateExtend f a i)⁻¹ * (x j.val * coordinateExtend f a j.val) =
        (x i)⁻¹ * x j.val
      rw [he, coordinateExtend_apply_of_not_mem f a j.property.2, mul_one, mul_one]
  · funext j
    change (x i * coordinateExtend f a i)⁻¹ * (x (f j) * coordinateExtend f a (f j)) =
      ((x i)⁻¹ * x (f j)) * a j
    rw [he, mul_one, coordinateExtend_apply, mul_assoc]

end
end HZFormalization
