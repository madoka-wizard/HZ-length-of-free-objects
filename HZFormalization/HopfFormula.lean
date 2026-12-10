import HZFormalization.FiveTerm
import HZFormalization.FreeGroupHomology

/-! # The integral Hopf formula from the five-term sequence -/

universe u

namespace HZFormalization

variable {X G : Type u} [Group G] (q : FreeGroup X →* G)

theorem integralTransgression_injective_of_free_presentation (hq : Function.Surjective q) :
    Function.Injective (integralTransgression q hq) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, hy⟩ := (exact_integralHomologyMap_transgression q hq x).mp hx
  letI := integralHomology_two_freeGroup_subsingleton X
  have hyzero : y = 0 := Subsingleton.elim _ _
  rw [hyzero, map_zero] at hy
  exact hy.symm

/-- The transgression identifies second homology with the kernel of the map from
relative abelianization to first homology of the free presentation group. -/
noncomputable def hopfTransgressionEquiv (hq : Function.Surjective q) :
    IntegralHomology G 2 ≃+ (relativeAbelianizationToHomology q).ker := by
  let t := (integralTransgression q hq).codRestrict (relativeAbelianizationToHomology q).ker
    fun x => (exact_transgression_relativeAbelianizationToHomology q hq).apply_apply_eq_zero x
  apply AddEquiv.ofBijective t
  refine ⟨fun _ _ h => integralTransgression_injective_of_free_presentation q hq (congrArg Subtype.val h), ?_⟩
  intro z
  obtain ⟨x, hx⟩ := (exact_transgression_relativeAbelianizationToHomology q hq z.val).mp z.property
  exact ⟨x, Subtype.ext hx⟩

@[simp] theorem hopfTransgressionEquiv_val (hq : Function.Surjective q) (x : IntegralHomology G 2) :
    (hopfTransgressionEquiv q hq x).val = integralTransgression q hq x := rfl

/-- The intersection of the relation subgroup with the derived group, inside the relation subgroup. -/
abbrev HopfIntersection : Subgroup q.ker := (commutator (FreeGroup X)).comap q.ker.subtype

/-- The quotient of the intersection by the commutators of relations with the free group. -/
abbrev HopfQuotient := HopfIntersection q ⧸ (relativeCommutator q.ker).comap (HopfIntersection q).subtype

/-- A kernel element maps trivially to first homology precisely when it belongs
to the intersection in the Hopf formula. -/
theorem relation_in_hopfIntersection_iff (r : q.ker) :
    relativeAbelianizationToHomology q (Additive.ofMul (RelativeAbelianization.of q.ker r)) = 0 ↔
      r ∈ HopfIntersection q := by
  let e := integralH1EquivAbelianization (FreeGroup X)
  have hab := (QuotientGroup.eq_one_iff (N := commutator (FreeGroup X)) r.val)
  constructor
  · intro h
    apply hab.mp
    have he := congrArg e h
    rw [relativeAbelianizationToHomology_of, map_zero] at he
    exact he
  · intro h
    apply e.injective
    rw [relativeAbelianizationToHomology_of, map_zero]
    exact hab.mpr h

private def hopfIntersectionMap : HopfIntersection q →* Multiplicative (relativeAbelianizationToHomology q).ker where
  toFun x := Multiplicative.ofAdd ⟨Additive.ofMul (RelativeAbelianization.of q.ker x.val),
    (relation_in_hopfIntersection_iff q x.val).mpr x.property⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (RelativeAbelianization.of q.ker)
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul (RelativeAbelianization.of q.ker) x.val y.val

private theorem hopfIntersectionMap_surjective : Function.Surjective (hopfIntersectionMap q) := by
  intro a
  obtain ⟨r, hr⟩ := RelativeAbelianization.of_surjective q.ker a.toAdd.val.toMul
  have heq : Additive.ofMul (RelativeAbelianization.of q.ker r) = a.toAdd.val := hr
  have h : r ∈ HopfIntersection q := (relation_in_hopfIntersection_iff q r).mp (heq ▸ a.toAdd.property)
  exact ⟨⟨r, h⟩, Subtype.ext heq⟩

private theorem hopfIntersectionMap_ker :
    (hopfIntersectionMap q).ker = (relativeCommutator q.ker).comap (HopfIntersection q).subtype := by
  ext x
  change hopfIntersectionMap q x = 1 ↔ x.val ∈ relativeCommutator q.ker
  have hab := (QuotientGroup.eq_one_iff (N := relativeCommutator q.ker) x.val)
  exact ⟨fun h => hab.mp (congrArg (fun a => a.toAdd.val) h), fun h => Subtype.ext (hab.mpr h)⟩

instance : CommGroup (HopfQuotient q) where
  mul_comm x y := by
    let e := QuotientGroup.liftEquiv _ (hopfIntersectionMap_surjective q) (hopfIntersectionMap_ker q).symm
    apply e.injective
    rw [map_mul, map_mul, mul_comm]

/-- The Hopf formula for a free presentation. Its forward direction is induced by the
transgression, and its quotient uses actual normal subgroups of the free group. -/
noncomputable def hopfFormula (hq : Function.Surjective q) :
    IntegralHomology G 2 ≃+ Additive (HopfQuotient q) :=
  (hopfTransgressionEquiv q hq).trans
    (QuotientGroup.liftEquiv _ (hopfIntersectionMap_surjective q) (hopfIntersectionMap_ker q).symm).toAdditive.symm

@[simp] theorem integralTransgression_hopfFormula_symm_mk (hq : Function.Surjective q)
    (r : HopfIntersection q) :
    integralTransgression q hq ((hopfFormula q hq).symm (Additive.ofMul (QuotientGroup.mk' _ r))) =
      Additive.ofMul (RelativeAbelianization.of q.ker r.val) := by
  let e := QuotientGroup.liftEquiv _ (hopfIntersectionMap_surjective q) (hopfIntersectionMap_ker q).symm
  change integralTransgression q hq ((hopfTransgressionEquiv q hq).symm
    (e.toAdditive (Additive.ofMul (QuotientGroup.mk' _ r)))) = _
  rw [← hopfTransgressionEquiv_val, AddEquiv.apply_symm_apply]
  rfl

end HZFormalization
