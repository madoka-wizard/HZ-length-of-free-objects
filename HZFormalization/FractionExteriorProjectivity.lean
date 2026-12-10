import HZFormalization.PartialCoordinateBinaryTensorAlong
import HZFormalization.PartialCoordinateTensorProjectivity
import HZFormalization.ExteriorSquareProjectivity

/-! # The projective exterior square of a rational Ore fraction ring -/

namespace HZFormalization

open scoped MonoidAlgebra TensorProduct nonZeroDivisors
open OreLocalization Representation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000

universe u
variable (G : Type u) [Group G] [IsSolvable G] [UniqueProds G] [OreSet ℚ[G]⁰]

attribute [local instance] groupPowerOreSet partialCoordinateDiagonalModule partialCoordinateDiagonalTower

local notation "S" => ℚ[G]
local notation "D" => GroupAlgebraOreDivisionRing G

/-- The original group acts on its Ore fraction ring by left multiplication. -/
def fractionLeftRepresentation : Representation ℚ G D :=
  (Algebra.lsmul ℚ ℚ D).toMonoidHom.comp
    ((Units.coeHom D).comp (groupAlgebraOreUnit G))

omit [IsSolvable G] in
theorem fractionLeftRepresentation_apply (g : G) (x : D) :
    fractionLeftRepresentation G g x = (groupAlgebraOreUnit G g : D) * x := rfl

local notation "ρ" => fractionLeftRepresentation G
local notation "τ" => Representation.tprod ρ ρ

section Indexed

variable (I : Type u) [DecidableEq I] [Nontrivial I] (ι₂ : Fin 2 ≃ I)

local notation "F" => GroupPowerFraction G I
local notation "K" => groupPowerPartialSubalgebra G I
local notation "a(" i ")" => groupPowerFractionPointAlgHom G (ι₂ i)
local notation "E" => binaryFractionTensorEquivAlong G ι₂

private theorem diagonalIntoBinaryPower_of (g : G) :
    diagonalIntoPowerAlgHom G I (MonoidAlgebra.of ℚ G g) =
      a(0) (groupAlgebraOreUnit G g) * a(1) (groupAlgebraOreUnit G g) := by
  rw [diagonalIntoPowerAlgHom_of]
  have h₀ := congrArg Units.val (groupPowerFractionPointMap_unit G (ι₂ 0) g)
  have h₁ := congrArg Units.val (groupPowerFractionPointMap_unit G (ι₂ 1) g)
  change a(0) (groupAlgebraOreUnit G g) =
    (groupAlgebraOreUnit (I → G) (Pi.mulSingle (ι₂ 0) g) : F) at h₀
  change a(1) (groupAlgebraOreUnit G g) =
    (groupAlgebraOreUnit (I → G) (Pi.mulSingle (ι₂ 1) g) : F) at h₁
  rw [h₀, h₁]
  have hne : ι₂ 0 ≠ ι₂ 1 := (ι₂).injective.ne (by decide)
  have htuple : Pi.mulSingle (ι₂ 0) g * Pi.mulSingle (ι₂ 1) g = fun _ => g := by
    funext i
    obtain ⟨j, rfl⟩ := (ι₂).surjective i
    have hcases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hcases with rfl | rfl <;>
      simp [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne, hne, hne.symm]
  rw [← Units.val_mul, ← map_mul, htuple]

private theorem binaryFractionTensor_equivariant (g : G) (z : D ⊗[ℚ] D) :
    (E (τ g z) : F) = diagonalIntoPowerAlgHom G I (MonoidAlgebra.of ℚ G g) * (E z : F) := by
  let d := diagonalIntoPowerAlgHom G I (MonoidAlgebra.of ℚ G g)
  let u : D := groupAlgebraOreUnit G g
  let e := (K).val.toLinearMap.comp (E).toLinearMap
  have h : e.comp (τ g) = (LinearMap.mulLeft ℚ d).comp e := by
    apply TensorProduct.ext'
    intro x y
    change (E (TensorProduct.map (ρ g) (ρ g) (x ⊗ₜ[ℚ] y)) : F) =
      d * (E (x ⊗ₜ[ℚ] y) : F)
    rw [TensorProduct.map_tmul, fractionLeftRepresentation_apply, fractionLeftRepresentation_apply,
      binaryFractionTensorEquivAlong_tmul, binaryFractionTensorEquivAlong_tmul, map_mul, map_mul]
    rw [show d = a(0) u * a(1) u from diagonalIntoBinaryPower_of G I ι₂ g]
    exact (commute_groupPowerFractionPointMap_of_ne G ((ι₂).injective.ne (by decide : (0 : Fin 2) ≠ 1))
      x u).mul_mul_mul_comm (a(0) u) (a(1) y)
  exact LinearMap.congr_fun h z

/-- The binary tensor equivalence intertwines the diagonal group-algebra actions. -/
def binaryFractionTensorModuleEquiv : (τ).asModule ≃ₗ[S] K :=
  { (E).toLinearEquiv.toAddEquiv with
    map_smul' := fun b z => by
      let e := E
      change e ((τ).asAlgebraHom b z) = b • e z
      induction b using MonoidAlgebra.induction_on with
      | hM g =>
        rw [Representation.asAlgebraHom_of]
        apply Subtype.ext
        change (E (τ g z) : F) = ((MonoidAlgebra.of ℚ G g • e z : K) : F)
        rw [partialCoordinate_smul_val]
        exact binaryFractionTensor_equivariant G I ι₂ g z
      | hadd a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_smul]
      | hsmul q b hb => rw [map_smul, LinearMap.smul_apply, map_smul, hb, smul_assoc] }

end Indexed

/-- The exterior square of the fraction division ring with the diagonal action. -/
abbrev FractionExteriorModule :=
  (exteriorSquareRepresentation ρ).asModule

omit [IsSolvable G] in
/-- A group basis element acts by the exterior square of left multiplication. -/
theorem fractionExteriorModule_of_smul (g : G) (w : FractionExteriorModule G) :
    MonoidAlgebra.of ℚ G g • w = exteriorPower.map 2 (ρ g) w := by
  change (exteriorSquareRepresentation ρ).asAlgebraHom (MonoidAlgebra.of ℚ G g) w =
    exteriorPower.map 2 (ρ g) w
  rw [Representation.asAlgebraHom_of]
  rfl

/-- Corollary 6.9. The exterior square of the rational Ore fraction ring
is projective under the diagonal action of the original group. -/
theorem fractionExteriorModule_projective [Countable G] :
    Module.Projective S (FractionExteriorModule G) := by
  classical
  let I := ULift.{u} (Fin 2)
  let e : Fin 2 ≃ I := Equiv.ulift.symm
  letI : Module.Projective S (groupPowerPartialSubalgebra G I) := partialCoordinate_projective G I
  letI : Module.Projective S (τ).asModule :=
    Module.Projective.of_equiv' (binaryFractionTensorModuleEquiv G I e).symm
  exact exteriorSquareRepresentation_projective_of_tensor ρ

/-- Corollary 6.9. This exterior-square module is countably generated. -/
theorem fractionExteriorModule_countably_generated [Countable G] :
    ∃ T : Set (FractionExteriorModule G), T.Countable ∧ Submodule.span S T = ⊤ := by
  classical
  let I := ULift.{u} (Fin 2)
  let e : Fin 2 ≃ I := Equiv.ulift.symm
  letI := countable_partialCoordinateLocalization G I
  letI : Countable (groupPowerPartialSubalgebra G I) :=
    (partialCoordinateLocalizationEquiv G I).surjective.countable
  letI : Countable (D ⊗[ℚ] D) := (binaryFractionTensorEquivAlong G e).injective.countable
  letI : Countable (FractionExteriorModule G) := countable_exteriorSquareRepresentation ρ
  exact ⟨Set.univ, Set.countable_univ, Submodule.span_univ⟩

end
end HZFormalization
