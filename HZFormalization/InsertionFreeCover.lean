import HZFormalization.InsertionBaseFiltration
import HZFormalization.InsertionPartialFiltration
import Mathlib.Algebra.Module.Projective

/-! # The free source and filtration bounds for the insertion cover -/

namespace HZFormalization

open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

variable (C : OreTowerStage.{0}) (ι : Type*)

local notation "S" => MonoidAlgebra ℚ C.successor.carrier
local notation "V" => ι →₀ ℚ

attribute [local instance] insertionSuccessorModule

/-- The image of a basis vector, supported at degree zero. -/
def insertionFreeCoverGenerator (i : ι) : InsertionModule C V :=
  Pi.single 0 (1 ⊗ₜ[ℚ] Finsupp.single i 1)

/-- The insertion map from the free module on the chosen rational basis. -/
def insertionFreeCover : (ι →₀ S) →ₗ[S] InsertionModule C V :=
  Finsupp.linearCombination S (insertionFreeCoverGenerator C ι)

@[simp] theorem insertionFreeCover_single (i : ι) (a : S) :
    insertionFreeCover C ι (Finsupp.single i a) = a • insertionFreeCoverGenerator C ι i :=
  Finsupp.linearCombination_single S a i

theorem insertionFreeCover_range_le_base :
    (insertionFreeCover C ι).range ≤ insertionSuccessorBaseProduct C V := by
  rw [insertionFreeCover, Finsupp.range_linearCombination, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  change insertionFreeCoverGenerator C ι i 0 ∈ insertionBaseGrade C V
  refine ⟨1 ⊗ₜ[ℚ] Finsupp.single i 1, ?_⟩
  simp only [insertionFreeCoverGenerator, Pi.single_eq_same, insertionBaseGradeMap,
    TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply]

theorem insertionFreeCover_range_le_partial (n : ℕ) (hn : 0 < n) :
    (insertionFreeCover C ι).range ≤ insertionSuccessorPartialProduct C V n hn := by
  rw [insertionFreeCover, Finsupp.range_linearCombination, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  change insertionFreeCoverGenerator C ι i n ∈ insertionPartialGrade C V n
  rw [insertionFreeCoverGenerator, Pi.single_eq_of_ne hn.ne']
  exact (insertionPartialGrade C V n).zero_mem

/-- A split injection into the free module on a countable spanning family. -/
theorem exists_split_countable_finsupp {R U : Type*} [Semiring R] [AddCommMonoid U] [Module R U]
    [Module.Projective R U] (T : Set U) (hT : T.Countable) (hspan : Submodule.span R T = ⊤) :
    ∃ _ : Countable T, ∃ (j : U →ₗ[R] (T →₀ R)) (p : (T →₀ R) →ₗ[R] U),
      p.comp j = LinearMap.id := by
  let p := Finsupp.linearCombination R (Subtype.val : T → U)
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe, hspan]
  obtain ⟨j, hj⟩ := Module.projective_lifting_property p (LinearMap.id (R := R) (M := U)) hp
  exact ⟨hT.to_subtype, j, p, hj⟩

/-- The filtered map of Lemma 6.13, before the injectivity and coinvariant conditions. -/
theorem insertionFreeCover_comp_bounds {U : Type*} [AddCommMonoid U] [Module S U]
    (j : U →ₗ[S] (ι →₀ S)) :
    ((insertionFreeCover C ι).comp j).range ≤ insertionSuccessorBaseProduct C V ∧
      ∀ n (hn : 0 < n), ((insertionFreeCover C ι).comp j).range ≤ insertionSuccessorPartialProduct C V n hn := by
  have h : ((insertionFreeCover C ι).comp j).range ≤ (insertionFreeCover C ι).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨j x, rfl⟩
  exact ⟨h.trans (insertionFreeCover_range_le_base C ι),
    fun n hn => h.trans (insertionFreeCover_range_le_partial C ι n hn)⟩

end
end HZFormalization
