import HZFormalization.RelativeBarHomology
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The connecting homomorphism in low-degree integral group homology -/

universe u

namespace HZFormalization

open Finsupp

variable {G H : Type u} [Group G] [Group H] (f : G →* H)

/-- Degree three of the differential in the trivial-coefficient bar complex. -/
noncomputable def trivialBarBoundaryThree (R G : Type u) [CommRing R] [Group G] :
    (G × G × G →₀ R) →ₗ[R] (G × G →₀ R) :=
  (groupHomology.d₃₂ (trivialCoefficients R G)).hom

@[simp] theorem trivialBarBoundaryThree_single (R : Type u) [CommRing R]
    (p : G × G × G) (a : R) :
    trivialBarBoundaryThree R G (single p a) =
      single p.2 a - single (p.1 * p.2.1, p.2.2) a +
        single (p.1, p.2.1 * p.2.2) a - single (p.1, p.2.1) a :=
  groupHomology.d₃₂_single (A := trivialCoefficients R G) p a

theorem trivialBarBoundaryThree_natural (R : Type u) [CommRing R] :
    (lmapDomain R R (Prod.map f f)).comp (trivialBarBoundaryThree R G) =
      (trivialBarBoundaryThree R H).comp (lmapDomain R R (Prod.map f (Prod.map f f))) := by
  apply Finsupp.lhom_ext
  rintro ⟨g, h, i⟩ a
  simp only [LinearMap.comp_apply]
  rw [trivialBarBoundaryThree_single, map_sub, map_add, map_sub]
  simp [map_mul]

@[simp] theorem trivialBarBoundary_boundaryThree (R : Type u) [CommRing R]
    (x : G × G × G →₀ R) :
    trivialBarBoundary R G (trivialBarBoundaryThree R G x) = 0 := by
  exact groupHomology.d₃₂_apply_mem_cycles₂ (A := trivialCoefficients R G) x

/-- The cycles of the trivial integral bar complex in degree two. -/
noncomputable abbrev IntegralBarCyclesTwo (G : Type u) [Group G] :=
  groupHomology.cycles₂ (trivialCoefficients IntegralCoefficients.{u} G)

/-- The standard projection from integral two-cycles to second homology. -/
noncomputable def integralBarClassTwo (G : Type u) [Group G] :
    IntegralBarCyclesTwo G →ₗ[IntegralCoefficients.{u}] IntegralHomology G 2 :=
  (groupHomology.H2π (trivialCoefficients IntegralCoefficients.{u} G)).hom

theorem integralBarClassTwo_surjective (G : Type u) [Group G] :
    Function.Surjective (integralBarClassTwo G) :=
  (ModuleCat.epi_iff_surjective (groupHomology.H2π (trivialCoefficients IntegralCoefficients.{u} G))).mp inferInstance

theorem integralBarClassTwo_eq_zero_iff (z : IntegralBarCyclesTwo G) :
    integralBarClassTwo G z = 0 ↔ ∃ y, trivialBarBoundaryThree IntegralCoefficients.{u} G y = z.val :=
  groupHomology.H2π_eq_zero_iff z

/-- The boundary of a chain lifting a two-cycle lies in the relative degree-one chains. -/
noncomputable def relativeBoundaryOfLift (x : G × G →₀ IntegralCoefficients.{u})
    (hx : trivialBarBoundary IntegralCoefficients.{u} H (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) x) = 0) :
    RelativeBarOne IntegralCoefficients.{u} f :=
  ⟨trivialBarBoundary IntegralCoefficients.{u} G x, by
    change lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f (trivialBarBoundary IntegralCoefficients.{u} G x) = 0
    change ((lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f).comp (trivialBarBoundary IntegralCoefficients.{u} G)) x = 0
    rw [trivialBarBoundary_natural]
    exact hx⟩

@[simp] theorem coe_relativeBoundaryOfLift (x : G × G →₀ IntegralCoefficients.{u}) (hx) :
    (relativeBoundaryOfLift f x hx : G →₀ IntegralCoefficients.{u}) = trivialBarBoundary IntegralCoefficients.{u} G x := rfl

theorem relativeBarClass_boundaryOfLift_eq {x y : G × G →₀ IntegralCoefficients.{u}} {hx hy}
    (hxy : lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) x = lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) y) :
    relativeBarClass f (relativeBoundaryOfLift f x hx) =
      relativeBarClass f (relativeBoundaryOfLift f y hy) := by
  let d : RelativeBarTwo IntegralCoefficients.{u} f := ⟨x - y, by
    change lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) (x - y) = 0
    rw [map_sub, hxy, sub_self]⟩
  have h : relativeBoundaryOfLift f x hx - relativeBoundaryOfLift f y hy =
      relativeBarBoundary IntegralCoefficients.{u} f d := by
    apply Subtype.ext
    exact (map_sub (trivialBarBoundary IntegralCoefficients.{u} G) x y).symm
  rw [← sub_eq_zero, ← map_sub, h, relativeBarClass_boundary]

private noncomputable def liftPairs (hf : Function.Surjective f) :
    (H × H →₀ IntegralCoefficients.{u}) →ₗ[IntegralCoefficients.{u}] (G × G →₀ IntegralCoefficients.{u}) :=
  lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map (Function.surjInv hf) (Function.surjInv hf))

private theorem map_liftPairs (hf : Function.Surjective f) (z : H × H →₀ IntegralCoefficients.{u}) :
    lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) (liftPairs f hf z) = z := by
  have heq : (Prod.map f f) ∘ Prod.map (Function.surjInv hf) (Function.surjInv hf) = id := by
    funext ⟨a, b⟩
    change (f (Function.surjInv hf a), f (Function.surjInv hf b)) = (a, b)
    rw [Function.rightInverse_surjInv hf a, Function.rightInverse_surjInv hf b]
  change mapDomain (Prod.map f f) (mapDomain _ z) = z
  rw [← mapDomain_comp, heq, mapDomain_id]

private theorem liftedCycle_boundary (hf : Function.Surjective f) (z : IntegralBarCyclesTwo H) :
    trivialBarBoundary IntegralCoefficients.{u} H (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) (liftPairs f hf z.val)) = 0 := by
  rw [map_liftPairs]
  exact z.property

private noncomputable def connectingCycles (hf : Function.Surjective f) :
    IntegralBarCyclesTwo H →ₗ[IntegralCoefficients.{u}] RelativeBarH1 IntegralCoefficients.{u} f :=
  let d := (trivialBarBoundary IntegralCoefficients.{u} G).comp ((liftPairs f hf).comp (IntegralBarCyclesTwo H).subtype)
  (relativeBarClass f).comp (d.codRestrict (RelativeBarOne IntegralCoefficients.{u} f) fun z =>
    (relativeBoundaryOfLift f _ (liftedCycle_boundary f hf z)).property)

private theorem connectingCycles_of_lift (hf : Function.Surjective f) (z : IntegralBarCyclesTwo H)
    (x : G × G →₀ IntegralCoefficients.{u}) (hx : lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) x = z.val) :
    connectingCycles f hf z = relativeBarClass f
      (relativeBoundaryOfLift f x (by rw [hx]; exact z.property)) := by
  change relativeBarClass f (relativeBoundaryOfLift f (liftPairs f hf z.val)
    (liftedCycle_boundary f hf z)) = _
  exact relativeBarClass_boundaryOfLift_eq f ((map_liftPairs f hf z.val).trans hx.symm)

private theorem connectingCycles_boundary (hf : Function.Surjective f) (z : IntegralBarCyclesTwo H)
    (hz : integralBarClassTwo H z = 0) : connectingCycles f hf z = 0 := by
  obtain ⟨y, hy⟩ := (integralBarClassTwo_eq_zero_iff z).mp hz
  have hp : Function.Surjective (Prod.map f (Prod.map f f)) := hf.prodMap (hf.prodMap hf)
  obtain ⟨w, hw⟩ := Finsupp.mapDomain_surjective hp y
  have hmap : lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) (trivialBarBoundaryThree IntegralCoefficients.{u} G w) = z.val := by
    change ((lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f)).comp (trivialBarBoundaryThree IntegralCoefficients.{u} G)) w = z.val
    rw [trivialBarBoundaryThree_natural]
    exact (congrArg (trivialBarBoundaryThree IntegralCoefficients.{u} H) hw).trans hy
  rw [connectingCycles_of_lift f hf z _ hmap]
  have hzero : relativeBoundaryOfLift f (trivialBarBoundaryThree IntegralCoefficients.{u} G w)
      (by rw [hmap]; exact z.property) = 0 := by
    apply Subtype.ext
    exact trivialBarBoundary_boundaryThree IntegralCoefficients.{u} w
  rw [hzero, map_zero]

/-- The connecting map from second integral homology to the first homology of the kernel
complex. Its computation on a cycle uses the boundary of any lifted chain. -/
noncomputable def barConnecting (hf : Function.Surjective f) :
    IntegralHomology H 2 →ₗ[IntegralCoefficients.{u}] RelativeBarH1 IntegralCoefficients.{u} f :=
  ((integralBarClassTwo H).ker.liftQ (connectingCycles f hf) fun z hz =>
    connectingCycles_boundary f hf z hz).comp
    ((integralBarClassTwo H).quotKerEquivOfSurjective
      (integralBarClassTwo_surjective H)).symm.toLinearMap

theorem barConnecting_of_lift (hf : Function.Surjective f) (z : IntegralBarCyclesTwo H)
    (x : G × G →₀ IntegralCoefficients.{u}) (hx : lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) x = z.val) :
    barConnecting f hf (integralBarClassTwo H z) = relativeBarClass f
      (relativeBoundaryOfLift f x (by rw [hx]; exact z.property)) := by
  unfold barConnecting
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  exact connectingCycles_of_lift f hf z x hx

private theorem chainsMap_two_hom : (groupHomology.chainsMap₂ f
    (trivialCoefficientMap (R := IntegralCoefficients.{u}) f)).hom =
      lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) := by
  apply Finsupp.lhom_ext
  intro p a
  simp [groupHomology.chainsMap₂, trivialCoefficientMap]
  rfl

/-- A homomorphism maps two-cycles to two-cycles. -/
noncomputable def integralBarCycleMapTwo : IntegralBarCyclesTwo G →ₗ[IntegralCoefficients.{u}] IntegralBarCyclesTwo H :=
  (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f)).restrict fun x hx => by
    change trivialBarBoundary IntegralCoefficients.{u} H (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) x) = 0
    change ((trivialBarBoundary IntegralCoefficients.{u} H).comp (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f))) x = 0
    rw [← trivialBarBoundary_natural]
    change lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f (trivialBarBoundary IntegralCoefficients.{u} G x) = 0
    have h : trivialBarBoundary IntegralCoefficients.{u} G x = 0 := hx
    rw [h, map_zero]

@[simp] theorem coe_integralBarCycleMapTwo (z : IntegralBarCyclesTwo G) :
    (integralBarCycleMapTwo f z).val = lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) z.val := rfl

theorem integralBarClassTwo_natural (z : IntegralBarCyclesTwo G) :
    integralHomologyMap f 2 (integralBarClassTwo G z) =
      integralBarClassTwo H (integralBarCycleMapTwo f z) := by
  change groupHomology.map f (trivialCoefficientMap f) 2 (groupHomology.H2π _ z) = _
  rw [groupHomology.H2π_comp_map_apply]
  apply congrArg (integralBarClassTwo H)
  apply Subtype.ext
  rw [groupHomology.coe_mapCycles₂, coe_integralBarCycleMapTwo]
  exact LinearMap.congr_fun (chainsMap_two_hom f) z.val

/-- Exactness at the second homology of the target of the surjection. -/
theorem exact_integralHomologyMap_barConnecting (hf : Function.Surjective f) :
    Function.Exact (integralHomologyMap f 2) (barConnecting f hf) := by
  intro y
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := integralBarClassTwo_surjective H y
    rw [barConnecting_of_lift f hf z (liftPairs f hf z.val) (map_liftPairs f hf z.val)] at hy
    have hz : relativeBoundaryOfLift f (liftPairs f hf z.val) (liftedCycle_boundary f hf z) ∈
        LinearMap.range (relativeBarBoundary IntegralCoefficients.{u} f) := (Submodule.Quotient.mk_eq_zero _).mp hy
    obtain ⟨v, hv⟩ := hz
    let x := liftPairs f hf z.val - v.val
    have hx : trivialBarBoundary IntegralCoefficients.{u} G x = 0 := by
      change trivialBarBoundary IntegralCoefficients.{u} G (liftPairs f hf z.val - v.val) = 0
      rw [map_sub, sub_eq_zero]
      exact (congrArg Subtype.val hv).symm
    let w : IntegralBarCyclesTwo G := ⟨x, hx⟩
    refine ⟨integralBarClassTwo G w, ?_⟩
    rw [integralBarClassTwo_natural]
    apply congrArg (integralBarClassTwo H)
    apply Subtype.ext
    rw [coe_integralBarCycleMapTwo]
    change lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) (liftPairs f hf z.val - v.val) = z.val
    have hv' : lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) v.val = 0 := v.property
    rw [map_sub, map_liftPairs, hv', sub_zero]
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := integralBarClassTwo_surjective G x
    rw [integralBarClassTwo_natural, barConnecting_of_lift f hf _ z.val rfl]
    have hzero : relativeBoundaryOfLift f z.val (integralBarCycleMapTwo f z).property = 0 :=
      Subtype.ext z.property
    rw [hzero, map_zero]

/-- Every one-chain with trivial coefficients is a cycle. This is the quotient map to
first integral homology. -/
noncomputable def integralBarClassOne (G : Type u) [Group G] :
    (G →₀ IntegralCoefficients.{u}) →ₗ[IntegralCoefficients.{u}] IntegralHomology G 1 :=
  let A := trivialCoefficients IntegralCoefficients.{u} G
  (groupHomology.H1π A).hom.comp (groupHomology.cycles₁IsoOfIsTrivial A).inv.hom

theorem integralBarClassOne_surjective (G : Type u) [Group G] :
    Function.Surjective (integralBarClassOne G) := by
  let A := trivialCoefficients IntegralCoefficients.{u} G
  exact ((ModuleCat.epi_iff_surjective (groupHomology.H1π A)).mp inferInstance).comp
    (groupHomology.cycles₁IsoOfIsTrivial A).symm.toLinearEquiv.surjective

theorem integralBarClassOne_eq_zero_iff (x : G →₀ IntegralCoefficients.{u}) :
    integralBarClassOne G x = 0 ↔ ∃ y, trivialBarBoundary IntegralCoefficients.{u} G y = x := by
  change groupHomology.H1π (trivialCoefficients IntegralCoefficients.{u} G)
    ((groupHomology.cycles₁IsoOfIsTrivial (trivialCoefficients IntegralCoefficients.{u} G)).inv x) = 0 ↔ _
  rw [groupHomology.H1π_eq_zero_iff, groupHomology.cycles₁IsoOfIsTrivial_inv_apply]
  rfl

private theorem chainsMap_one_hom : (groupHomology.chainsMap₁ f
    (trivialCoefficientMap (R := IntegralCoefficients.{u}) f)).hom = lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f := by
  apply Finsupp.lhom_ext
  intro p a
  simp [groupHomology.chainsMap₁, trivialCoefficientMap]
  rfl

theorem integralBarClassOne_natural (x : G →₀ IntegralCoefficients.{u}) :
    integralHomologyMap f 1 (integralBarClassOne G x) =
      integralBarClassOne H (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f x) := by
  let A := trivialCoefficients IntegralCoefficients.{u} G
  let B := trivialCoefficients IntegralCoefficients.{u} H
  change groupHomology.map f (trivialCoefficientMap f) 1
    (groupHomology.H1π A ((groupHomology.cycles₁IsoOfIsTrivial A).inv x)) =
      groupHomology.H1π B ((groupHomology.cycles₁IsoOfIsTrivial B).inv (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f x))
  rw [groupHomology.H1π_comp_map_apply]
  apply congrArg (groupHomology.H1π B)
  apply Subtype.ext
  rw [groupHomology.coe_mapCycles₁, groupHomology.cycles₁IsoOfIsTrivial_inv_apply]
  have h := LinearMap.congr_fun (chainsMap_one_hom f)
    ((groupHomology.cycles₁IsoOfIsTrivial A).inv x).val
  rw [groupHomology.cycles₁IsoOfIsTrivial_inv_apply] at h
  exact h

/-- The map on degree-one homology induced by inclusion of the kernel complex. -/
noncomputable def relativeBarToFirstHomology : RelativeBarH1 IntegralCoefficients.{u} f →ₗ[IntegralCoefficients.{u}] IntegralHomology G 1 :=
  (LinearMap.range (relativeBarBoundary IntegralCoefficients.{u} f)).liftQ
    ((integralBarClassOne G).comp (RelativeBarOne IntegralCoefficients.{u} f).subtype) (by
      rintro _ ⟨x, rfl⟩
      exact (integralBarClassOne_eq_zero_iff _).mpr ⟨x.val, rfl⟩)

@[simp] theorem relativeBarToFirstHomology_class (x : RelativeBarOne IntegralCoefficients.{u} f) :
    relativeBarToFirstHomology f (relativeBarClass f x) = integralBarClassOne G x.val := rfl

/-- Exactness at the first homology of the kernel complex. -/
theorem exact_barConnecting_relativeBarToFirstHomology (hf : Function.Surjective f) :
    Function.Exact (barConnecting f hf) (relativeBarToFirstHomology f) := by
  intro y
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := (LinearMap.range (relativeBarBoundary IntegralCoefficients.{u} f)).mkQ_surjective y
    change relativeBarToFirstHomology f (relativeBarClass f z) = 0 at hy
    rw [relativeBarToFirstHomology_class] at hy
    obtain ⟨x, hx⟩ := (integralBarClassOne_eq_zero_iff _).mp hy
    have hz : trivialBarBoundary IntegralCoefficients.{u} H (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) x) = 0 := by
      change ((trivialBarBoundary IntegralCoefficients.{u} H).comp (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f))) x = 0
      rw [← trivialBarBoundary_natural]
      change lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f (trivialBarBoundary IntegralCoefficients.{u} G x) = 0
      rw [hx]
      exact z.property
    let w : IntegralBarCyclesTwo H := ⟨_, hz⟩
    refine ⟨integralBarClassTwo H w, ?_⟩
    rw [barConnecting_of_lift f hf w x rfl]
    exact congrArg (relativeBarClass f) (Subtype.ext hx)
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := integralBarClassTwo_surjective H x
    rw [barConnecting_of_lift f hf z _ (map_liftPairs f hf z.val), relativeBarToFirstHomology_class]
    exact (integralBarClassOne_eq_zero_iff _).mpr ⟨liftPairs f hf z.val, rfl⟩

/-- Exactness at the first homology of the source of the surjection. -/
theorem exact_relativeBarToFirstHomology_integralHomologyMap (hf : Function.Surjective f) :
    Function.Exact (relativeBarToFirstHomology f) (integralHomologyMap f 1) := by
  intro y
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := integralBarClassOne_surjective G y
    rw [integralBarClassOne_natural] at hy
    obtain ⟨x, hx⟩ := (integralBarClassOne_eq_zero_iff _).mp hy
    let w := liftPairs f hf x
    have h : lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f (trivialBarBoundary IntegralCoefficients.{u} G w) = lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f z := by
      change ((lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f).comp (trivialBarBoundary IntegralCoefficients.{u} G)) w = _
      rw [trivialBarBoundary_natural]
      change trivialBarBoundary IntegralCoefficients.{u} H (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) (liftPairs f hf x)) = _
      rwa [map_liftPairs]
    let v : RelativeBarOne IntegralCoefficients.{u} f := ⟨z - trivialBarBoundary IntegralCoefficients.{u} G w, by
      change lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f (z - trivialBarBoundary IntegralCoefficients.{u} G w) = 0
      rw [map_sub, h, sub_self]⟩
    refine ⟨relativeBarClass f v, ?_⟩
    rw [relativeBarToFirstHomology_class]
    change integralBarClassOne G (z - trivialBarBoundary IntegralCoefficients.{u} G w) = _
    rw [map_sub, (integralBarClassOne_eq_zero_iff _).mpr ⟨w, rfl⟩, sub_zero]
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (LinearMap.range (relativeBarBoundary IntegralCoefficients.{u} f)).mkQ_surjective x
    change integralHomologyMap f 1 (relativeBarToFirstHomology f (relativeBarClass f z)) = 0
    rw [relativeBarToFirstHomology_class, integralBarClassOne_natural]
    have hz : lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f z.val = 0 := z.property
    rw [hz, map_zero]

theorem integralHomologyMap_one_surjective (hf : Function.Surjective f) :
    Function.Surjective (integralHomologyMap f 1) := by
  intro y
  obtain ⟨z, rfl⟩ := integralBarClassOne_surjective H y
  obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective hf z
  refine ⟨integralBarClassOne G x, ?_⟩
  rw [integralBarClassOne_natural]
  exact congrArg (integralBarClassOne H) hx

end HZFormalization
