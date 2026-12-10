import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Maps

/-! # The augmentation ideal and its image in an algebra of operators -/

namespace HZFormalization

open scoped MonoidAlgebra

variable (K G : Type*) [CommRing K] [Monoid G]

/-- The group-algebra augmentation sending every group element to one. -/
noncomputable def groupRingAugmentation : K[G] →ₐ[K] K :=
  MonoidAlgebra.lift K K G (1 : G →* K)

@[simp] theorem groupRingAugmentation_of (g : G) :
    groupRingAugmentation K G (MonoidAlgebra.of K G g) = 1 := by
  rw [groupRingAugmentation, MonoidAlgebra.lift_of]
  rfl

@[simp] theorem groupRingAugmentation_single (g : G) (c : K) :
    groupRingAugmentation K G (MonoidAlgebra.single g c) = c := by
  simp [groupRingAugmentation, MonoidAlgebra.lift_single]

/-- The kernel of the group-algebra augmentation. -/
noncomputable def groupRingAugmentationIdeal : Ideal K[G] :=
  RingHom.ker (groupRingAugmentation K G).toRingHom

theorem groupRingAugmentationIdeal_eq_span :
    groupRingAugmentationIdeal K G =
      Ideal.span (Set.range fun g => MonoidAlgebra.of K G g - 1) := by
  let I := Ideal.span (Set.range fun g => MonoidAlgebra.of K G g - 1)
  have hgen (g : G) : MonoidAlgebra.of K G g - 1 ∈ I := Ideal.subset_span ⟨g, rfl⟩
  have h (x : K[G]) : x - groupRingAugmentation K G x • (1 : K[G]) ∈ I := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simpa only [map_zero, zero_smul, sub_zero] using I.zero_mem
    | add x y hx hy =>
      rw [map_add, add_smul, add_sub_add_comm]
      exact I.add_mem hx hy
    | single g c =>
      rw [groupRingAugmentation_single]
      rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.of K G g by
        simp [MonoidAlgebra.of_apply], ← smul_sub]
      exact I.smul_of_tower_mem c (hgen g)
  apply le_antisymm
  · intro x hx
    change groupRingAugmentation K G x = 0 at hx
    simpa only [hx, zero_smul, sub_zero] using h x
  · apply Ideal.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change groupRingAugmentation K G (MonoidAlgebra.of K G g - 1) = 0
    simp

theorem groupRingAugmentationIdeal_map_lift {R : Type*} [Ring R] [Algebra K R] (f : G →* R) :
    (groupRingAugmentationIdeal K G).map (MonoidAlgebra.lift K R G f).toRingHom =
      Ideal.span (Set.range fun g => f g - 1) := by
  rw [groupRingAugmentationIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext g
  change MonoidAlgebra.lift K R G f (MonoidAlgebra.of K G g - 1) = f g - 1
  rw [map_sub, map_one, MonoidAlgebra.lift_of]

end HZFormalization
