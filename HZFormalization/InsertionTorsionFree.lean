import HZFormalization.InsertionScalarTorsionFree
import HZFormalization.InsertionNaturality
import HZFormalization.TensorLinearFormSeparation

/-! # Torsion freeness of the insertion module in every auxiliary space -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors
open OreLocalization

noncomputable section

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 180000

variable (C : OreTowerStage.{0}) (V : Type*) [AddCommGroup V] [Module ℚ V]

local notation "S" => MonoidAlgebra ℚ C.successor.carrier
local notation "U" => InsertionModule C V

/-- The torsion-free action of Lemma 6.12 for arbitrary auxiliary rational vector spaces. -/
theorem insertionSuccessorRepresentation_ne_zero (a : S) (ha : a ≠ 0) (x : U) (hx : x ≠ 0) :
    insertionSuccessorRepresentation C V a x ≠ 0 := by
  have he : ∃ n, x n ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨n, hn⟩ := he
  obtain ⟨f, hf⟩ := exists_linearForm_map_tensor_ne_zero (K := ℚ)
    (A := symmetricInsertionFraction C n) (V := V) (x n) hn
  let L := insertionChangeVectorSpaceLinear C f
  have hL : L x ≠ 0 := by
    intro h
    have h' := congrFun h n
    change insertionChangeVectorSpace C f x n = 0 at h'
    rw [insertionChangeVectorSpace_apply] at h'
    exact hf h'
  intro hzero
  have hcomm : L (insertionSuccessorRepresentation C V a x) =
      insertionSuccessorRepresentation C ℚ a (L x) := L.map_smul a x
  rw [hzero, map_zero] at hcomm
  exact insertionScalarRepresentation_ne_zero C a ha (L x) hL hcomm.symm

theorem insertionSuccessorRepresentation_injective (a : S) (ha : a ≠ 0) :
    Function.Injective (insertionSuccessorRepresentation C V a) := by
  apply (injective_iff_map_eq_zero (insertionSuccessorRepresentation C V a)).mpr
  intro x hx
  by_contra h
  exact insertionSuccessorRepresentation_ne_zero C V a ha x h hx

/-- In the Ore module localization the natural map into the fraction scalar extension is injective. -/
theorem insertionOreLocalizationUnit_injective :
    Function.Injective (fun x : U => (x /ₒ (1 : S⁰) : OreLocalization S⁰ U)) := by
  intro x y h
  obtain ⟨s, t, hxy, hst⟩ := oreDiv_eq_iff.mp h
  have hs : (s : S) = t := by simpa only [OneMemClass.coe_one, mul_one] using hst
  have hlin := insertionSuccessorRepresentation_injective C V (s : S) (nonZeroDivisors.coe_ne_zero s)
  apply hlin
  change insertionSuccessorRepresentation C V (s : S) y = insertionSuccessorRepresentation C V t x at hxy
  rw [← hs] at hxy
  exact hxy.symm

end
end HZFormalization
