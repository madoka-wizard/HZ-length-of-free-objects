import HZFormalization.PartialCoordinateOre
import HZFormalization.DiagonalCoordinateSplit
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Retractions of partial-coordinate denominator multiplication -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

variable (G : Type*) [Group G]
variable {I J : Type*}

/-- The diagonal map into the numerator group algebra. -/
def groupPowerDiagonalGroupAlgebraMap (I : Type*) :
    MonoidAlgebra ℚ G →ₐ[ℚ] MonoidAlgebra ℚ (I → G) :=
  MonoidAlgebra.mapDomainAlgHom ℚ ℚ
    { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }

@[simp] theorem groupPowerDiagonalGroupAlgebraMap_of (I : Type*) (g : G) :
    groupPowerDiagonalGroupAlgebraMap G I (MonoidAlgebra.of ℚ G g) =
      MonoidAlgebra.of ℚ (I → G) (fun _ => g) := by
  simp only [groupPowerDiagonalGroupAlgebraMap, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  rfl

variable (f : J ↪ I) (i : I) (hi : i ∉ Set.range f)

private abbrev SplitCoordinates := G × (DiagonalCoordinateRemainder f i → G)

private def groupAlgebraCoordinateSplit :
    MonoidAlgebra ℚ (I → G) ≃ₗ[ℚ] SplitCoordinates G f i →₀ MonoidAlgebra ℚ (J → G) :=
  (Finsupp.domLCongr (diagonalCoordinateSplit (G := G) f i hi)).trans (Finsupp.curryLinearEquiv ℚ)

private theorem groupAlgebraCoordinateSplit_of (x : I → G) :
    groupAlgebraCoordinateSplit G f i hi (MonoidAlgebra.of ℚ (I → G) x) =
      Finsupp.single (diagonalCoordinateSplit f i hi x).1
        (MonoidAlgebra.of ℚ (J → G) (diagonalCoordinateSplit f i hi x).2) := by
  change (Finsupp.curryLinearEquiv ℚ) ((Finsupp.domLCongr (diagonalCoordinateSplit f i hi))
    (Finsupp.single x (1 : ℚ))) = _
  rw [Finsupp.domLCongr_single]
  exact Finsupp.curry_single _ _

private def diagonalCoordinateTranslate (g : G) : SplitCoordinates G f i ≃ SplitCoordinates G f i :=
  (Equiv.mulLeft g).prodCongr (Equiv.refl _)

private theorem groupAlgebraCoordinateSplit_left (g : G) (r : MonoidAlgebra ℚ (I → G)) :
    groupAlgebraCoordinateSplit G f i hi (MonoidAlgebra.of ℚ (I → G) (fun _ => g) * r) =
      (Finsupp.domLCongr (R := ℚ) (diagonalCoordinateTranslate G f i g))
        (groupAlgebraCoordinateSplit G f i hi r) := by
  induction r using MonoidAlgebra.induction_on with
  | hM x =>
    rw [← map_mul (MonoidAlgebra.of ℚ (I → G)), groupAlgebraCoordinateSplit_of,
      groupAlgebraCoordinateSplit_of, Finsupp.domLCongr_single, diagonalCoordinateSplit_left]
    rfl
  | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, map_add]
  | hsmul q a ha => rw [mul_smul_comm, map_smul, ha, map_smul, map_smul]

private theorem groupAlgebraCoordinateSplit_right_of (a : J → G) (r : MonoidAlgebra ℚ (I → G)) :
    groupAlgebraCoordinateSplit G f i hi (r * MonoidAlgebra.of ℚ (I → G) (coordinateExtend f a)) =
      Finsupp.mapRange.linearMap ((LinearMap.mul ℚ (MonoidAlgebra ℚ (J → G))).flip
        (MonoidAlgebra.of ℚ (J → G) a)) (groupAlgebraCoordinateSplit G f i hi r) := by
  induction r using MonoidAlgebra.induction_on with
  | hM x =>
    rw [← map_mul (MonoidAlgebra.of ℚ (I → G)), groupAlgebraCoordinateSplit_of,
      groupAlgebraCoordinateSplit_of, diagonalCoordinateSplit_right,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    rw [map_mul (MonoidAlgebra.of ℚ (J → G))]
    rfl
  | hadd x y hx hy => rw [add_mul, map_add, hx, hy, map_add, map_add]
  | hsmul q x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, map_smul]

private theorem groupAlgebraCoordinateSplit_right (t : MonoidAlgebra ℚ (J → G))
    (r : MonoidAlgebra ℚ (I → G)) :
    groupAlgebraCoordinateSplit G f i hi (r * groupPowerGroupAlgebraMap G f t) =
      Finsupp.mapRange.linearMap ((LinearMap.mul ℚ (MonoidAlgebra ℚ (J → G))).flip t)
        (groupAlgebraCoordinateSplit G f i hi r) := by
  induction t using MonoidAlgebra.induction_on with
  | hM a =>
    rw [groupPowerGroupAlgebraMap_of]
    exact groupAlgebraCoordinateSplit_right_of G f i hi a r
  | hadd a b ha hb =>
    rw [map_add, mul_add, map_add, ha, hb]
    apply Finsupp.ext
    intro j
    simp only [Finsupp.add_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      LinearMap.flip_apply]
    exact (map_add ((LinearMap.mul ℚ (MonoidAlgebra ℚ (J → G))) (groupAlgebraCoordinateSplit G f i hi r j)) a b).symm
  | hsmul q a ha =>
    rw [map_smul, mul_smul_comm, map_smul, ha]
    apply Finsupp.ext
    intro j
    simp only [Finsupp.smul_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      LinearMap.flip_apply]
    exact (map_smul ((LinearMap.mul ℚ (MonoidAlgebra ℚ (J → G))) (groupAlgebraCoordinateSplit G f i hi r j)) q a).symm

include i hi in
/-- For a nonzero proper-coordinate denominator, right multiplication on the ambient numerator
ring admits a retraction commuting with left multiplication by the diagonal group algebra. -/
theorem coordinate_denominator_has_retraction [NoZeroDivisors (MonoidAlgebra ℚ (J → G))]
    (t : MonoidAlgebra ℚ (J → G)) (ht : t ≠ 0) :
    ∃ F : MonoidAlgebra ℚ (I → G) →ₗ[ℚ] MonoidAlgebra ℚ (I → G),
      (∀ a : MonoidAlgebra ℚ G, ∀ x, F (groupPowerDiagonalGroupAlgebraMap G I a * x) =
        groupPowerDiagonalGroupAlgebraMap G I a * F x) ∧
      ∀ x, F (x * groupPowerGroupAlgebraMap G f t) = x := by
  let T := (LinearMap.mul ℚ (MonoidAlgebra ℚ (J → G))).flip t
  have hT : Function.Injective T := fun _ _ h => mul_right_cancel₀ ht h
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  let E := groupAlgebraCoordinateSplit G f i hi
  let L : (SplitCoordinates G f i →₀ MonoidAlgebra ℚ (J → G)) →ₗ[ℚ]
      SplitCoordinates G f i →₀ MonoidAlgebra ℚ (J → G) := Finsupp.mapRange.linearMap l
  let F := E.symm.toLinearMap.comp (L.comp E.toLinearMap)
  refine ⟨F, ?_, ?_⟩
  · intro a x
    induction a using MonoidAlgebra.induction_on with
    | hM g =>
      rw [groupPowerDiagonalGroupAlgebraMap_of]
      apply E.injective
      change E (E.symm (L (E (MonoidAlgebra.of ℚ (I → G) (fun _ => g) * x)))) =
        E (MonoidAlgebra.of ℚ (I → G) (fun _ => g) * E.symm (L (E x)))
      simp only [LinearEquiv.apply_symm_apply]
      unfold E
      rw [groupAlgebraCoordinateSplit_left, groupAlgebraCoordinateSplit_left]
      simp only [LinearEquiv.apply_symm_apply]
      apply Finsupp.ext
      intro j
      simp only [L, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
        Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    | hadd a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_mul]
    | hsmul q a ha => rw [map_smul, smul_mul_assoc, map_smul, ha, smul_mul_assoc]
  · intro x
    apply E.injective
    change E (E.symm (L (E (x * groupPowerGroupAlgebraMap G f t)))) = E x
    rw [LinearEquiv.apply_symm_apply]
    unfold E
    rw [groupAlgebraCoordinateSplit_right]
    apply Finsupp.ext
    intro j
    exact DFunLike.congr_fun hl ((groupAlgebraCoordinateSplit G f i hi x) j)

/-- In an ambient domain, a product of proper-coordinate denominators also
admits a diagonal-linear retraction. -/
theorem partial_denominator_has_retraction_of_domain [NoZeroDivisors (MonoidAlgebra ℚ (I → G))]
    (s : MonoidAlgebra ℚ (I → G)) (hs : s ∈ partialCoordinateDenominators G I) :
    ∃ F : MonoidAlgebra ℚ (I → G) →ₗ[ℚ] MonoidAlgebra ℚ (I → G),
      (∀ a : MonoidAlgebra ℚ G, ∀ x, F (groupPowerDiagonalGroupAlgebraMap G I a * x) =
        groupPowerDiagonalGroupAlgebraMap G I a * F x) ∧ ∀ x, F (x * s) = x := by
  induction hs using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨J, hJ, t, rfl⟩ := hs
    let e : J ↪ I := Function.Embedding.subtype (· ∈ J)
    let F := groupPowerGroupAlgebraMap G e
    letI : NoZeroDivisors (MonoidAlgebra ℚ (J → G)) :=
      Function.Injective.noZeroDivisors F (groupPowerGroupAlgebraMap_injective G e) (map_zero F) (map_mul F)
    have hm : ∃ j, j ∉ J := by
      by_contra! h
      exact hJ (Set.eq_univ_of_forall h)
    obtain ⟨j, hj⟩ := hm
    have hj' : j ∉ Set.range e := by
      rintro ⟨u, rfl⟩
      exact hj u.property
    exact coordinate_denominator_has_retraction G e j hj' t
      (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
  | one =>
    exact ⟨LinearMap.id, fun _ _ => rfl, fun _ => mul_one _⟩
  | mul s t _ _ hs ht =>
    obtain ⟨F, hF, hFs⟩ := hs
    obtain ⟨H, hH, hHt⟩ := ht
    refine ⟨F.comp H, ?_, ?_⟩
    · intro a x
      change F (H (groupPowerDiagonalGroupAlgebraMap G I a * x)) = _
      rw [hH, hF]
      rfl
    · intro x
      change F (H (x * (s * t))) = x
      rw [← mul_assoc, hHt, hFs]

/-- A product of proper-coordinate denominators admits a diagonal-linear retraction. -/
theorem partial_denominator_has_retraction [UniqueProds G]
    (s : MonoidAlgebra ℚ (I → G)) (hs : s ∈ partialCoordinateDenominators G I) :
    ∃ F : MonoidAlgebra ℚ (I → G) →ₗ[ℚ] MonoidAlgebra ℚ (I → G),
      (∀ a : MonoidAlgebra ℚ G, ∀ x, F (groupPowerDiagonalGroupAlgebraMap G I a * x) =
        groupPowerDiagonalGroupAlgebraMap G I a * F x) ∧ ∀ x, F (x * s) = x :=
  partial_denominator_has_retraction_of_domain G s hs

end
end HZFormalization
