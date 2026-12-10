import HZFormalization.DistinguishedCoordinateComparison

/-! # First terms of group elements and of purely positive-coordinate fractions -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

variable {I J : Type*}

/-- An embedding into the positive coordinates of a distinguished-coordinate product. -/
def positiveCoordinateEmbedding (f : I ↪ J) : I ↪ Option J :=
  ⟨fun i => some (f i), fun _ _ h => f.injective (Option.some.inj h)⟩

variable (G : Type*) [Group G]

private theorem coordinateExtend_positive_none (f : I ↪ J) (x : I → G) :
    coordinateExtend (positiveCoordinateEmbedding f) x none = 1 :=
  coordinateExtend_apply_of_not_mem _ _ (by rintro ⟨i, h⟩; cases h)

private theorem coordinateExtend_positive_some (f : I ↪ J) (x : I → G) :
    (fun j => coordinateExtend (positiveCoordinateEmbedding f) x (some j)) = coordinateExtend f x := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    exact (coordinateExtend_apply (positiveCoordinateEmbedding f) x i).trans (coordinateExtend_apply f x i).symm
  · have hn : some j ∉ Set.range (positiveCoordinateEmbedding f) := by
      rintro ⟨i, hi⟩
      exact hj ⟨i, Option.some.inj hi⟩
    rw [coordinateExtend_apply_of_not_mem _ _ hn, coordinateExtend_apply_of_not_mem _ _ hj]

variable [IsSolvable G] [UniqueProds G]

attribute [local instance] groupPowerOreSet

theorem distinguishedCoordinateNumerator_positive (f : I ↪ J) (r : MonoidAlgebra ℚ (I → G)) :
    distinguishedCoordinateNumerator G J
      (MonoidAlgebra.mapDomainRingHom ℚ (coordinateExtend (positiveCoordinateEmbedding f)) r) =
    MonoidAlgebra.single 1 (groupPowerFractionMap G f (oreFractionNumerator _ r)) := by
  let e := positiveCoordinateEmbedding f
  let F : MonoidAlgebra ℚ (I → G) →+* MonoidAlgebra (GroupPowerFraction G J) G :=
    MonoidAlgebra.singleOneRingHom.comp ((groupPowerFractionMap G f).comp (oreFractionNumerator _))
  have single (x : I → G) (q : ℚ) :
      distinguishedCoordinateNumerator G J
        (MonoidAlgebra.mapDomainRingHom ℚ (coordinateExtend e) (MonoidAlgebra.single x q)) =
      F (MonoidAlgebra.single x q) := by
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      distinguishedCoordinateNumerator_single]
    rw [coordinateExtend_positive_none, coordinateExtend_positive_some]
    congr 1
    change _ = groupAlgebraOreMap (coordinateExtend f) (coordinateExtend_injective f)
      (oreFractionNumerator _ (MonoidAlgebra.single x q))
    simp only [groupAlgebraOreMap_numerator, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  have eq : (distinguishedCoordinateNumerator G J).comp
      (MonoidAlgebra.mapDomainRingHom ℚ (coordinateExtend e)) = F :=
    MonoidAlgebra.ringHom_ext (single 1) (fun g => single g 1)
  exact DFunLike.congr_fun eq r

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

@[simp] theorem distinguishedCoordinateTerm_numerator (r : MonoidAlgebra ℚ (Option I → G)) :
    distinguishedCoordinateTerm G I (oreFractionNumerator _ r) =
    groupAlgebraFirstTerm (distinguishedCoordinateNumerator G I r) := by
  unfold distinguishedCoordinateTerm
  rw [oreFractionTermHom_numerator]
  rfl

omit [IsSolvable G] [UniqueProds G] in
private theorem firstTerm_single {D : Type*} [DivisionRing D] (g : G) (a : Dˣ) :
    groupAlgebraFirstTerm (MonoidAlgebra.single g (a : D)) = ((g, a) : G × Dˣ) := by
  classical
  have h : GroupAlgebraHasFirstTerm (MonoidAlgebra.single g (a : D)) g (a : D) := by
    refine ⟨by simp, a.ne_zero, fun j hj => ?_⟩
    simp [hj.ne']
  refine (groupAlgebraFirstTerm_eq h).trans ?_
  exact congrArg (fun v : G × Dˣ => (v : WithZero (G × Dˣ))) (Prod.ext rfl (Units.ext rfl))

theorem distinguishedCoordinateTerm_unit (x : Option I → G) :
    distinguishedCoordinateTerm G I (groupAlgebraOreUnit (Option I → G) x : GroupPowerFraction G (Option I)) =
      ((x none, groupAlgebraOreUnit (I → G) (fun i => x (some i))) : G × (GroupPowerFraction G I)ˣ) := by
  change distinguishedCoordinateTerm G I (oreFractionNumerator _ (MonoidAlgebra.single x 1)) = _
  rw [distinguishedCoordinateTerm_numerator, distinguishedCoordinateNumerator_single]
  exact firstTerm_single G (x none) (groupAlgebraOreUnit (I → G) (fun i => x (some i)))

private def scalarFirstTerm : GroupPowerFraction G J →*₀ WithZero (G × (GroupPowerFraction G J)ˣ) :=
  groupAlgebraFirstTerm.comp (MonoidAlgebra.singleOneRingHom.toMonoidWithZeroHom)

/-- A fraction using only the positive coordinates has distinguished exponent one. -/
theorem distinguishedCoordinateTerm_positive (f : I ↪ J) {x : GroupPowerFraction G I} (hx : x ≠ 0) :
    distinguishedCoordinateTerm G J (groupPowerFractionMap G (positiveCoordinateEmbedding f) x) =
      ((1, Units.mk0 _ ((map_ne_zero (groupPowerFractionMap G f)).mpr hx)) : G × (GroupPowerFraction G J)ˣ) := by
  let F := (distinguishedCoordinateTerm G J).comp
    (groupPowerFractionMap G (positiveCoordinateEmbedding f)).toMonoidWithZeroHom
  let F' := (scalarFirstTerm G (J := J)).comp (groupPowerFractionMap G f).toMonoidWithZeroHom
  have heq : F = F' := by
    apply oreFractionTermMap_ext
    intro r
    change distinguishedCoordinateTerm G J (groupAlgebraOreMap
        (coordinateExtend (positiveCoordinateEmbedding f)) (coordinateExtend_injective _) (oreFractionNumerator _ r)) =
      groupAlgebraFirstTerm (MonoidAlgebra.single 1 (groupPowerFractionMap G f (oreFractionNumerator _ r)))
    rw [groupAlgebraOreMap_numerator, distinguishedCoordinateTerm_numerator, distinguishedCoordinateNumerator_positive]
  refine (DFunLike.congr_fun heq x).trans ?_
  exact firstTerm_single G 1 (Units.mk0 (groupPowerFractionMap G f x)
    ((map_ne_zero (groupPowerFractionMap G f)).mpr hx))

end
end HZFormalization
