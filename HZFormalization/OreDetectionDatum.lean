import HZFormalization.OreDetectionInput
import HZFormalization.DetectionSurfaceDefect

/-! # The wedge coefficient datum for Proposition 6.20 -/

namespace HZFormalization

open ExteriorSquareProduct
open scoped nonZeroDivisors

noncomputable section

set_option maxHeartbeats 160000
attribute [local instance] OreTowerStage.oreSet

private def bilinearActionCocycle {B V U : Type*} [Group B] [AddCommGroup V] [AddCommGroup U]
    (α : B →* MulAut (Multiplicative V)) (τ : B →* AddAut U)
    (c : V →ₗ[ℤ] V →ₗ[ℤ] U)
    (hc : ∀ b x y, τ b (c x y) = c (actionAdd α b x) (actionAdd α b y)) :
    ActionCocycle (τ.comp (SemidirectProduct.rightHom (φ := α))) where
  value g h := c g.left.toAdd (actionAdd α g.right h.left.toAdd)
  one_left g := by change c 0 _ = 0; simp
  one_right g := by change c _ (actionAdd α _ 0) = 0; simp
  cocycle g h i := by
    change τ g.right (c h.left.toAdd (actionAdd α h.right i.left.toAdd)) +
        c g.left.toAdd (actionAdd α g.right (h.left.toAdd + actionAdd α h.right i.left.toAdd)) =
      c g.left.toAdd (actionAdd α g.right h.left.toAdd) +
        c (g.left.toAdd + actionAdd α g.right h.left.toAdd) (actionAdd α (g.right * h.right) i.left.toAdd)
    rw [hc, actionAdd_add, actionAdd_mul, map_add, map_add, LinearMap.add_apply]
    abel

variable (C : OreTowerStage.{0})

local notation "S" => OreTowerGroupAlgebra C
local notation "D" => C.Fraction
local notation "Y" => C.successor.carrier
local notation "α" => divisionSuccessorAction C.fractionUnits
local notation "W" => (⋀[ℚ]^2 D)

/-- View the additive group-algebra action as automorphisms of the tagged group. -/
def oreCoefficientAction (M : Type) [AddCommGroup M] [Module S M] : C.carrier →* MulAut (Multiplicative M) where
  toFun b := (groupAlgebraModuleAction C.carrier M b).toMultiplicative
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

@[simp] theorem oreCoefficientAction_apply (M : Type) [AddCommGroup M] [Module S M]
    (b : C.carrier) (m : M) : actionAdd (oreCoefficientAction C M) b m =
      MonoidAlgebra.of ℚ C.carrier b • m := rfl

variable [Module (OreTowerGroupAlgebra C) (⋀[ℚ]^2 C.Fraction)]

/-- Compatibility of the exterior-square module with the left multiplication action on the Ore field. -/
def OreWedgeAction : Prop :=
  ∀ b (x y : D), actionAdd (oreCoefficientAction C W) b (wedge ℚ x y) =
    wedge ℚ (actionAdd α b x) (actionAdd α b y)

variable {A : Type} [Group A] (aToC : A →* C.carrier)
variable (hW : OreWedgeAction C)

private def detectionBaseCocycle : ActionCocycle
    ((groupAlgebraModuleAction C.carrier W).comp (oreSuccessorProjection C)) :=
  bilinearActionCocycle α (groupAlgebraModuleAction C.carrier W)
    (detectionHalfPairing (LinearMap.id : W →ₗ[ℚ] W))
    (detectionHalfPairing_equivariant α (oreCoefficientAction C W) LinearMap.id (fun b x y => hW b x y))

/-- The stage datum on the one-coordinate detection group, with the half-wedge cocycle. -/
def oreDetectionDatum : OreTowerDatum C aToC Y W where
  sigma := C.successorInclusion.comp aToC
  rho := oreSuccessorProjection C
  rho_sigma := by rw [← MonoidHom.comp_assoc, oreSuccessorProjection_comp_inclusion, MonoidHom.id_comp]
  cocycle := detectionBaseCocycle C hW
  cocycle_sigma _ _ := by
    change detectionHalfPairing (LinearMap.id : W →ₗ[ℚ] W) 0 _ = 0
    simp

variable {M : Type} [AddCommGroup M] [Module ℚ M] [Module (OreTowerGroupAlgebra C) M]
variable (j : (⋀[ℚ]^2 C.Fraction) →ₗ[OreTowerGroupAlgebra C] M)

local notation "β" => oreCoefficientAction C M
local notation "jQ" => j.toAddMonoidHom.toRatLinearMap

include hW in
/-- The coefficient map transports equivariance of the half-wedge cocycle. -/
theorem oreDetectionHalfPairing_equivariant : BilinearCocycleEquivariant α β (detectionHalfPairing jQ) := by
  apply detectionHalfPairing_equivariant
  intro b x y
  change MonoidAlgebra.of ℚ C.carrier b • j (wedge ℚ x y) = j (wedge ℚ (actionAdd α b x) (actionAdd α b y))
  rw [← j.map_smul]
  exact congrArg j (hW b x y)

local notation "D₀" => oreDetectionDatum C aToC hW
local notation "hc" => oreDetectionHalfPairing_equivariant C hW j

/-- Equation (6.10) identifies the pushed-out datum with the bilinear semidirect extension. -/
def oreDetectionDatumComparison : OreTowerDatum.Extension D₀ j ≃* DetectionExtension α β jQ hc where
  toFun x := ⟨⟨x.coefficient, x.base.left⟩, x.base.right⟩
  invFun x := ⟨x.left.central, ⟨x.left.base, x.right⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · apply CocycleExtension.ext
      · change x.coefficient + actionAdd β x.base.right y.coefficient +
          j (detectionHalfPairing LinearMap.id x.base.left.toAdd (actionAdd α x.base.right y.base.left.toAdd)) =
          x.coefficient + actionAdd β x.base.right y.coefficient +
            detectionHalfPairing jQ x.base.left.toAdd (actionAdd α x.base.right y.base.left.toAdd)
        rw [detectionHalfPairing_apply, detectionHalfPairing_apply, LinearMap.id_apply]
        exact congrArg (fun z => x.coefficient + actionAdd β x.base.right y.coefficient + z)
          (j.toAddMonoidHom.toRatLinearMap.map_smul (1 / 2 : ℚ)
            (wedge ℚ x.base.left.toAdd (actionAdd α x.base.right y.base.left.toAdd)))
      · rfl
    · rfl

@[simp] theorem oreDetectionDatumComparison_over :
    (bilinearSemidirectProjection α β (detectionHalfPairing jQ) hc).comp
      (oreDetectionDatumComparison C aToC hW j).toMonoidHom = OreTowerDatum.extensionProjection D₀ j := rfl

@[simp] theorem oreDetectionDatumComparison_sigma (a : A) :
    oreDetectionDatumComparison C aToC hW j (OreTowerDatum.extensionSigma D₀ j a) =
      SemidirectProduct.inr (aToC a) := rfl

end
end HZFormalization
