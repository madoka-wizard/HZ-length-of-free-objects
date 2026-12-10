import HZFormalization.OreAntiInvolution
import HZFormalization.DetectionWedgeCoinvariants
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # Group inversion on the Ore fraction division ring of a rational group algebra -/

namespace HZFormalization

open scoped nonZeroDivisors
open MulOpposite

noncomputable section

variable (B : Type*) [Group B]

/-- The ring homomorphism to the opposite group algebra induced by group inversion. -/
def groupAlgebraInversion : MonoidAlgebra ℚ B →+* (MonoidAlgebra ℚ B)ᵐᵒᵖ :=
  (MonoidAlgebra.lift ℚ _ B
    ((MonoidHom.op (MonoidAlgebra.of ℚ B)).comp (MulEquiv.inv' B).toMonoidHom)).toRingHom

@[simp] theorem groupAlgebraInversion_of (b : B) :
    groupAlgebraInversion B (MonoidAlgebra.of ℚ B b) = op (MonoidAlgebra.of ℚ B b⁻¹) := by
  change (MonoidAlgebra.lift ℚ _ B _) (MonoidAlgebra.of ℚ B b) = _
  rw [MonoidAlgebra.lift_of]
  rfl

theorem groupAlgebraInversion_involutive :
    Function.Involutive fun r => unop (groupAlgebraInversion B r) := by
  let R := MonoidAlgebra ℚ B
  let σ : R →ₗ[ℚ] R :=
    ((opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom.comp
      (groupAlgebraInversion B).toAddMonoidHom).toRatLinearMap
  have hσ (b : B) : σ (MonoidAlgebra.of ℚ B b) = MonoidAlgebra.of ℚ B b⁻¹ := by
    change unop (groupAlgebraInversion B (MonoidAlgebra.of ℚ B b)) = _
    rw [groupAlgebraInversion_of, unop_op]
  intro r
  change σ (σ r) = r
  induction r using MonoidAlgebra.induction_on with
  | hM b => rw [hσ, hσ, inv_inv]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

theorem groupAlgebraInversion_injective : Function.Injective (groupAlgebraInversion B) :=
  fun _ _ h => (groupAlgebraInversion_involutive B).injective (congrArg unop h)

variable [NoZeroDivisors (MonoidAlgebra ℚ B)] [OreLocalization.OreSet (MonoidAlgebra ℚ B)⁰]

/-- The Ore fraction division ring of the rational group algebra. -/
abbrev GroupAlgebraOreDivisionRing := OreFractionDivisionRing (MonoidAlgebra ℚ B)

/-- The canonical image of the group in the units of its Ore fraction ring. -/
def groupAlgebraOreUnit : B →* (GroupAlgebraOreDivisionRing B)ˣ :=
  ((oreFractionNumerator (MonoidAlgebra ℚ B)).toMonoidHom.comp (MonoidAlgebra.of ℚ B)).toHomUnits

omit [NoZeroDivisors (MonoidAlgebra ℚ B)] in
theorem groupAlgebraOreUnit_injective : Function.Injective (groupAlgebraOreUnit B) := by
  intro b d h
  apply MonoidAlgebra.of_injective (R := ℚ) (M := B)
  apply oreFractionNumerator_injective (R := MonoidAlgebra ℚ B)
  exact congrArg Units.val h

/-- The rational-linear anti-involution on the Ore fraction division ring. -/
def groupAlgebraOreInversion : GroupAlgebraOreDivisionRing B →ₗ[ℚ] GroupAlgebraOreDivisionRing B :=
  oreFractionAntiLinearMap (groupAlgebraInversion B) (groupAlgebraInversion_injective B)

theorem groupAlgebraOreInversion_involutive : Function.Involutive (groupAlgebraOreInversion B) :=
  oreFractionAntiHom_involutive (groupAlgebraInversion B) (groupAlgebraInversion_injective B)
    (groupAlgebraInversion_involutive B)

theorem groupAlgebraOreInversion_mul (x y : GroupAlgebraOreDivisionRing B) :
    groupAlgebraOreInversion B (x * y) = groupAlgebraOreInversion B y * groupAlgebraOreInversion B x :=
  oreFractionAntiHom_mul (groupAlgebraInversion B) (groupAlgebraInversion_injective B) x y

@[simp] theorem groupAlgebraOreInversion_one : groupAlgebraOreInversion B 1 = 1 := by
  change unop (oreFractionAntiHom (groupAlgebraInversion B) (groupAlgebraInversion_injective B) 1) = 1
  rw [map_one, unop_one]

@[simp] theorem groupAlgebraOreInversion_unit (b : B) :
    groupAlgebraOreInversion B (groupAlgebraOreUnit B b : GroupAlgebraOreDivisionRing B) =
      ↑(groupAlgebraOreUnit B b)⁻¹ := by
  rw [← map_inv (groupAlgebraOreUnit B)]
  change unop (oreFractionAntiHom (groupAlgebraInversion B) (groupAlgebraInversion_injective B)
    (oreFractionNumerator (MonoidAlgebra ℚ B) (MonoidAlgebra.of ℚ B b))) = _
  rw [oreFractionAntiHom_numerator, groupAlgebraInversion_of, unop_op]
  rfl

/-- The nonzero wedge used in Proposition 6.20, for the actual group algebra Ore field. -/
theorem groupAlgebraOre_wedge_not_mem_relations (S : Set B) (b : B) (hb : b⁻¹ ≠ b) :
    ExteriorSquareProduct.wedge ℚ (groupAlgebraOreUnit B b : GroupAlgebraOreDivisionRing B) 1 ∉
      detectionWedgeRelations (groupAlgebraOreUnit B '' S) := by
  apply detection_wedge_not_mem_relations (groupAlgebraOreInversion B)
    (groupAlgebraOreInversion_mul B) (groupAlgebraOreInversion_one B)
  · rintro _ ⟨g, _, rfl⟩
    exact groupAlgebraOreInversion_unit B g
  · exact groupAlgebraOreInversion_unit B b
  · intro h
    apply hb
    apply groupAlgebraOreUnit_injective B
    rw [map_inv]
    exact Units.ext h

/-- A nonidentity element of a torsion-free group supplies the nonzero wedge. -/
theorem groupAlgebraOre_wedge_not_mem_relations_of_ne_one [IsMulTorsionFree B]
    (S : Set B) (b : B) (hb : b ≠ 1) :
    ExteriorSquareProduct.wedge ℚ (groupAlgebraOreUnit B b : GroupAlgebraOreDivisionRing B) 1 ∉
      detectionWedgeRelations (groupAlgebraOreUnit B '' S) :=
  groupAlgebraOre_wedge_not_mem_relations B S b ((inv_ne_self (a := b)).mpr hb)

end
end HZFormalization
