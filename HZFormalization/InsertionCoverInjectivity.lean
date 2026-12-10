import HZFormalization.InsertionNaturality
import HZFormalization.InsertionFreeCover
import HZFormalization.InsertionScalarTorsionFree

/-! # Reduction of cover injectivity to scalar insertion evaluation -/

namespace HZFormalization

open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 180000

variable (C : OreTowerStage.{0})

local notation "S" => MonoidAlgebra ℚ C.successor.carrier

attribute [local instance] insertionSuccessorModule

theorem insertionChangeVectorSpaceLinear_coverGenerator (ι : Type*) [DecidableEq ι] (i j : ι) :
    insertionChangeVectorSpaceLinear C (Finsupp.lapply (R := ℚ) (M := ℚ) j)
      (insertionFreeCoverGenerator C ι i) = if i = j then insertionScalarUnit C else 0 := by
  classical
  funext n
  change insertionChangeVectorSpace C (Finsupp.lapply (R := ℚ) (M := ℚ) j)
    (insertionFreeCoverGenerator C ι i) n = _
  rw [insertionChangeVectorSpace_apply]
  cases n with
  | zero =>
    simp only [insertionFreeCoverGenerator, Pi.single_eq_same, TensorProduct.map_tmul,
      LinearMap.id_apply, Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases h : i = j <;> simp [h, insertionScalarUnit]
  | succ n =>
    by_cases h : i = j <;> simp [h, insertionFreeCoverGenerator, insertionScalarUnit]

theorem insertionChangeVectorSpaceLinear_cover (ι : Type*) (j : ι) :
    (insertionChangeVectorSpaceLinear C (Finsupp.lapply (R := ℚ) (M := ℚ) j)).comp
      (insertionFreeCover C ι) =
    (insertionScalarEvaluation C).comp (Finsupp.lapply (R := S) (M := S) j) := by
  classical
  apply Finsupp.lhom_ext
  intro i a
  simp only [LinearMap.comp_apply, insertionFreeCover_single, map_smul,
    insertionChangeVectorSpaceLinear_coverGenerator, insertionScalarEvaluation_apply,
    Finsupp.lapply_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- A scalar evaluation injection gives a free cover injection for every basis. -/
theorem insertionFreeCover_injective_of_scalarEvaluation (ι : Type*)
    (h : Function.Injective (insertionScalarEvaluation C)) :
    Function.Injective (insertionFreeCover C ι) := by
  intro a b hab
  apply Finsupp.ext
  intro j
  apply h
  have ha := DFunLike.congr_fun (insertionChangeVectorSpaceLinear_cover C ι j) a
  have hb := DFunLike.congr_fun (insertionChangeVectorSpaceLinear_cover C ι j) b
  change insertionChangeVectorSpaceLinear C (Finsupp.lapply (R := ℚ) (M := ℚ) j)
    (insertionFreeCover C ι a) = insertionScalarEvaluation C (a j) at ha
  change insertionChangeVectorSpaceLinear C (Finsupp.lapply (R := ℚ) (M := ℚ) j)
    (insertionFreeCover C ι b) = insertionScalarEvaluation C (b j) at hb
  rw [← ha, ← hb, hab]

/-- The injective filtered map in Lemma 6.13 for a countably generated projective module. -/
theorem exists_insertionProjectiveCover_of_scalarEvaluation
    (hscalar : Function.Injective (insertionScalarEvaluation C))
    {P : Type*} [AddCommMonoid P] [Module S P] [Module.Projective S P]
    (T : Set P) (hT : T.Countable) (hspan : Submodule.span S T = ⊤) :
    ∃ _ : Countable T, ∃ j : P →ₗ[S] InsertionModule C (T →₀ ℚ), Function.Injective j ∧
      j.range ≤ insertionSuccessorBaseProduct C (T →₀ ℚ) ∧
      ∀ n (hn : 0 < n), j.range ≤ insertionSuccessorPartialProduct C (T →₀ ℚ) n hn := by
  obtain ⟨hcount, s, p, hps⟩ := exists_split_countable_finsupp T hT hspan
  have hs : Function.Injective s :=
    (show Function.LeftInverse p s from fun u => DFunLike.congr_fun hps u).injective
  refine ⟨hcount, (insertionFreeCover C T).comp s,
    (insertionFreeCover_injective_of_scalarEvaluation C T hscalar).comp hs, ?_⟩
  exact insertionFreeCover_comp_bounds C T s

theorem insertionFreeCover_injective (ι : Type*) : Function.Injective (insertionFreeCover C ι) :=
  insertionFreeCover_injective_of_scalarEvaluation C ι (insertionScalarEvaluation_injective C)

/-- A countably generated projective module admits the injective map with every filtration bound in Lemma 6.13. -/
theorem exists_insertionProjectiveCover_filtered {P : Type*} [AddCommMonoid P] [Module S P] [Module.Projective S P]
    (T : Set P) (hT : T.Countable) (hspan : Submodule.span S T = ⊤) :
    ∃ _ : Countable T, ∃ j : P →ₗ[S] InsertionModule C (T →₀ ℚ), Function.Injective j ∧
      j.range ≤ insertionSuccessorBaseProduct C (T →₀ ℚ) ∧
      ∀ n (hn : 0 < n), j.range ≤ insertionSuccessorPartialProduct C (T →₀ ℚ) n hn :=
  exists_insertionProjectiveCover_of_scalarEvaluation C (insertionScalarEvaluation_injective C) T hT hspan

end
end HZFormalization
