import HZFormalization.ActionCocycle
import HZFormalization.RationalOreTower
import Mathlib.Algebra.GroupWithZero.Action.Basic

/-! # The data and coefficient extensions used in Section 6.6 -/

namespace HZFormalization

noncomputable section

/-- The rational group algebra of an Ore tower stage. -/
abbrev OreTowerGroupAlgebra (C : OreTowerStage) := MonoidAlgebra ℚ C.carrier

/-- Restrict a rational group-algebra module to an additive group action of the group. -/
def groupAlgebraModuleAction (B M : Type*) [Group B] [AddCommGroup M] [Module (MonoidAlgebra ℚ B) M] :
    B →* AddAut M :=
  (DistribMulAction.toAddAut (MonoidAlgebra ℚ B)ˣ M).comp (MonoidAlgebra.of ℚ B).toHomUnits

@[simp] theorem groupAlgebraModuleAction_apply {B M : Type*} [Group B] [AddCommGroup M]
    [Module (MonoidAlgebra ℚ B) M] (b : B) (m : M) :
    groupAlgebraModuleAction B M b m = MonoidAlgebra.of ℚ B b • m := rfl

/-- The quotient-factor projection of the tower successor. -/
def oreSuccessorProjection (C : OreTowerStage) : C.successor.carrier →* C.carrier :=
  SemidirectProduct.rightHom

@[simp] theorem oreSuccessorProjection_comp_inclusion (C : OreTowerStage) :
    (oreSuccessorProjection C).comp C.successorInclusion = MonoidHom.id C.carrier :=
  SemidirectProduct.rightHom_comp_inr

/-- The distinguished infinite cyclic group at every level of the concrete tower. -/
def rationalOreTowerCyclicInclusion : (k : ℕ) → Multiplicative ℤ →* RationalOreTowerGroup k
  | 0 => MonoidHom.id _
  | k + 1 => (rationalOreTower k).successorInclusion.comp (rationalOreTowerCyclicInclusion k)

@[simp] theorem oreSuccessorProjection_comp_rationalOreTowerCyclicInclusion (k : ℕ) :
    (oreSuccessorProjection (rationalOreTower k)).comp (rationalOreTowerCyclicInclusion (k + 1)) =
      rationalOreTowerCyclicInclusion k := by
  rw [rationalOreTowerCyclicInclusion, ← MonoidHom.comp_assoc, oreSuccessorProjection_comp_inclusion,
    MonoidHom.id_comp]

variable (C : OreTowerStage) {A : Type*} [Group A] (aToC : A →* C.carrier)
variable (H U : Type*) [Group H] [AddCommGroup U] [Module (OreTowerGroupAlgebra C) U]

/-- A stage datum with a fixed distinguished homomorphism into the tower group. -/
structure OreTowerDatum where
  sigma : A →* H
  rho : H →* C.carrier
  rho_sigma : rho.comp sigma = aToC
  cocycle : ActionCocycle ((groupAlgebraModuleAction C.carrier U).comp rho)
  cocycle_sigma : ∀ a b, cocycle.value (sigma a) (sigma b) = 0

namespace OreTowerDatum

variable {C aToC H U} (D : OreTowerDatum C aToC H U)
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module (OreTowerGroupAlgebra C) M] [Module (OreTowerGroupAlgebra C) N]

/-- The action on coefficients through the datum's homomorphism. -/
def coefficientAction (M : Type*) [AddCommGroup M] [Module (OreTowerGroupAlgebra C) M] : H →* AddAut M :=
  (groupAlgebraModuleAction C.carrier M).comp D.rho

theorem coefficientAction_linear (e : M →ₗ[OreTowerGroupAlgebra C] N) (h : H) (m : M) :
    e (D.coefficientAction M h m) = D.coefficientAction N h (e m) := by
  change e (MonoidAlgebra.of ℚ C.carrier (D.rho h) • m) = MonoidAlgebra.of ℚ C.carrier (D.rho h) • e m
  exact e.map_smul _ _

/-- The normalized cocycle after applying a coefficient map. -/
def pushCocycle (f : U →ₗ[OreTowerGroupAlgebra C] M) : ActionCocycle (D.coefficientAction M) :=
  D.cocycle.map f.toAddMonoidHom (D.coefficientAction_linear f)

@[simp] theorem pushCocycle_value (f : U →ₗ[OreTowerGroupAlgebra C] M) (h k : H) :
    (D.pushCocycle f).value h k = f (D.cocycle.value h k) := rfl

/-- The actual group of (6.9). -/
abbrev Extension (f : U →ₗ[OreTowerGroupAlgebra C] M) := TwistedExtension (D.pushCocycle f)

/-- The distinguished section into the coefficient extension. -/
def extensionSigma (f : U →ₗ[OreTowerGroupAlgebra C] M) : A →* D.Extension f :=
  TwistedExtension.sectionHom D.sigma (fun a b => by rw [pushCocycle_value, D.cocycle_sigma, map_zero])

/-- The projection from a coefficient extension to the base of the datum. -/
def extensionProjection (f : U →ₗ[OreTowerGroupAlgebra C] M) : D.Extension f →* H :=
  TwistedExtension.projection _

@[simp] theorem extensionProjection_comp_sigma (f : U →ₗ[OreTowerGroupAlgebra C] M) :
    (D.extensionProjection f).comp (D.extensionSigma f) = D.sigma := rfl

/-- Apply a linear map to the coefficient coordinate while fixing the base coordinate. -/
def extensionMap (f : U →ₗ[OreTowerGroupAlgebra C] M) (e : M →ₗ[OreTowerGroupAlgebra C] N) :
    D.Extension f →* D.Extension (e.comp f) :=
  TwistedExtension.mapCoefficients e.toAddMonoidHom (D.coefficientAction_linear e) (fun _ _ => rfl)

@[simp] theorem extensionMap_comp_sigma (f : U →ₗ[OreTowerGroupAlgebra C] M)
    (e : M →ₗ[OreTowerGroupAlgebra C] N) :
    (D.extensionMap f e).comp (D.extensionSigma f) = D.extensionSigma (e.comp f) := by
  apply MonoidHom.ext
  intro a
  apply TwistedExtension.ext
  · exact map_zero e
  · rfl

@[simp] theorem extensionProjection_comp_map (f : U →ₗ[OreTowerGroupAlgebra C] M)
    (e : M →ₗ[OreTowerGroupAlgebra C] N) :
    (D.extensionProjection (e.comp f)).comp (D.extensionMap f e) = D.extensionProjection f := rfl

theorem extensionMap_surjective (f : U →ₗ[OreTowerGroupAlgebra C] M)
    (e : M →ₗ[OreTowerGroupAlgebra C] N) (he : Function.Surjective e) :
    Function.Surjective (D.extensionMap f e) :=
  TwistedExtension.mapCoefficients_surjective e.toAddMonoidHom _ _ he

theorem extensionMap_ker_le_center (f : U →ₗ[OreTowerGroupAlgebra C] M)
    (e : M →ₗ[OreTowerGroupAlgebra C] N)
    (hfix : ∀ h m, e m = 0 → D.coefficientAction M h m = m) :
    (D.extensionMap f e).ker ≤ Subgroup.center (D.Extension f) :=
  TwistedExtension.mapCoefficients_ker_le_center e.toAddMonoidHom _ _ hfix

end OreTowerDatum
end
end HZFormalization
