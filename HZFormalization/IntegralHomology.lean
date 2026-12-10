import Mathlib.Algebra.Ring.ULift
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-! # Group homology with trivial integral coefficients -/

universe u

namespace HZFormalization

open CategoryTheory

variable {R G H K : Type u} [CommRing R] [Group G] [Group H] [Group K]

/-- The trivial representation on the coefficient ring. -/
abbrev trivialCoefficients (R G : Type u) [CommRing R] [Group G] : Rep R G :=
  Rep.of (Representation.trivial R G R)

/-- The identity on the coefficient ring, viewed as an intertwiner. -/
def trivialCoefficientMap (f : G →* H) :
    trivialCoefficients R G ⟶ Rep.res f (trivialCoefficients R H) :=
  𝟙 (trivialCoefficients R G)

/-- The integral coefficients lifted to the universe of the group. -/
abbrev IntegralCoefficients := ULift.{u} ℤ

/-- Integral homology of the underlying abstract group. -/
noncomputable abbrev IntegralHomology (G : Type u) [Group G] (n : ℕ) :=
  groupHomology (trivialCoefficients IntegralCoefficients.{u} G) n

/-- The map induced by a homomorphism on integral homology. -/
noncomputable def integralHomologyMap (f : G →* H) (n : ℕ) :
    IntegralHomology G n ⟶ IntegralHomology H n :=
  groupHomology.map f (trivialCoefficientMap f) n

@[simp] theorem integralHomologyMap_id (n : ℕ) :
    integralHomologyMap (MonoidHom.id G) n = 𝟙 _ :=
  groupHomology.map_id n

theorem integralHomologyMap_comp (f : G →* H) (g : H →* K) (n : ℕ) :
    integralHomologyMap (g.comp f) n = integralHomologyMap f n ≫ integralHomologyMap g n := by
  simpa only [integralHomologyMap, trivialCoefficientMap, Functor.map_id, Category.comp_id] using
    (groupHomology.map_comp f g (trivialCoefficientMap f) (trivialCoefficientMap g) n)

/-- First integral homology is the additive form of abelianization. -/
noncomputable def integralH1EquivAbelianization (G : Type u) [Group G] :
    IntegralHomology G 1 ≃+ Additive (Abelianization G) :=
  (groupHomology.H1AddEquivOfIsTrivial (trivialCoefficients IntegralCoefficients.{u} G)).trans
    (((TensorProduct.congr (LinearEquiv.refl ℤ (Additive (Abelianization G)))
      (ULift.ringEquiv : IntegralCoefficients.{u} ≃+* ℤ).toAddEquiv.toIntLinearEquiv).trans
        (TensorProduct.rid ℤ (Additive (Abelianization G)))).toAddEquiv)

theorem integralH1EquivAbelianization_single (g : G) :
    let A := trivialCoefficients IntegralCoefficients.{u} G
    integralH1EquivAbelianization G
      (groupHomology.H1π A ((groupHomology.cycles₁IsoOfIsTrivial A).inv (Finsupp.single g 1))) =
      Additive.ofMul (Abelianization.of g) := by
  dsimp only
  rw [integralH1EquivAbelianization, AddEquiv.trans_apply, groupHomology.H1AddEquivOfIsTrivial_single]
  simp [TensorProduct.congr_tmul, ULift.ringEquiv]

theorem integralH1EquivAbelianization_natural (f : G →* H) (x : IntegralHomology G 1) :
    integralH1EquivAbelianization H (integralHomologyMap f 1 x) =
      Additive.ofMul (Abelianization.map f (integralH1EquivAbelianization G x).toMul) := by
  let A := trivialCoefficients IntegralCoefficients.{u} G
  let B := trivialCoefficients IntegralCoefficients.{u} H
  have hsurj : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk'_surjective _
  obtain ⟨g, hg⟩ := hsurj (integralH1EquivAbelianization G x).toMul
  have hx : groupHomology.H1π A
      ((groupHomology.cycles₁IsoOfIsTrivial A).inv (Finsupp.single g 1)) = x := by
    apply (integralH1EquivAbelianization G).injective
    rw [integralH1EquivAbelianization_single, hg]
    rfl
  have hcycle : groupHomology.mapCycles₁ f (trivialCoefficientMap f)
      ((groupHomology.cycles₁IsoOfIsTrivial A).inv (Finsupp.single g 1)) =
      (groupHomology.cycles₁IsoOfIsTrivial B).inv (Finsupp.single (f g) 1) := by
    apply Subtype.ext
    rw [groupHomology.coe_mapCycles₁, groupHomology.cycles₁IsoOfIsTrivial_inv_apply,
      groupHomology.cycles₁IsoOfIsTrivial_inv_apply]
    simp [groupHomology.chainsMap₁, trivialCoefficientMap]
    rfl
  rw [← hx, integralHomologyMap, groupHomology.H1π_comp_map_apply, hcycle,
    integralH1EquivAbelianization_single, integralH1EquivAbelianization_single]
  change Additive.ofMul (Abelianization.of (f g)) =
    Additive.ofMul (Abelianization.map f (Abelianization.of g))
  rw [Abelianization.map_of]

/-- First integral homology of an abelian group is the group in additive notation. -/
noncomputable def integralH1EquivComm (G : Type u) [CommGroup G] :
    IntegralHomology G 1 ≃+ Additive G :=
  (integralH1EquivAbelianization G).trans (Abelianization.equivOfComm (H := G)).symm.toAdditive

theorem integralH1EquivComm_natural {A B : Type u} [CommGroup A] [CommGroup B]
    (f : A →* B) (x : IntegralHomology A 1) :
    integralH1EquivComm B (integralHomologyMap f 1 x) = f.toAdditive (integralH1EquivComm A x) := by
  let e := (Abelianization.equivOfComm (H := B)).toAdditive
  apply e.injective
  change e (e.symm (integralH1EquivAbelianization B (integralHomologyMap f 1 x))) = _
  rw [e.apply_symm_apply, integralH1EquivAbelianization_natural]
  have h : Abelianization.of ((integralH1EquivComm A x).toMul) =
      (integralH1EquivAbelianization A x).toMul :=
    (Abelianization.equivOfComm (H := A)).apply_symm_apply _
  exact congrArg Additive.ofMul (congrArg (Abelianization.map f) h.symm)

theorem integralHomologyMap_one_bijective_iff (f : G →* H) :
    Function.Bijective (integralHomologyMap f 1) ↔ Function.Bijective (Abelianization.map f) := by
  let eG : IntegralHomology G 1 ≃ Abelianization G := (integralH1EquivAbelianization G).toEquiv
  let eH : IntegralHomology H 1 ≃ Abelianization H := (integralH1EquivAbelianization H).toEquiv
  have hn (x : IntegralHomology G 1) : eH (integralHomologyMap f 1 x) = Abelianization.map f (eG x) :=
    integralH1EquivAbelianization_natural f x
  constructor
  · intro h
    have heq : ⇑(Abelianization.map f) = eH ∘ (integralHomologyMap f 1) ∘ eG.symm := by
      funext x
      change _ = eH (integralHomologyMap f 1 (eG.symm x))
      rw [hn, eG.apply_symm_apply]
    rw [heq]
    exact eH.bijective.comp (h.comp eG.symm.bijective)
  · intro h
    have heq : ⇑(integralHomologyMap f 1) = eH.symm ∘ (Abelianization.map f) ∘ eG := by
      funext x
      change _ = eH.symm (Abelianization.map f (eG x))
      rw [← hn, eH.symm_apply_apply]
    rw [heq]
    exact eH.symm.bijective.comp (h.comp eG.bijective)

end HZFormalization
