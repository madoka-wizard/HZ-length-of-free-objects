import HZFormalization.InsertionPartialGradeProjectivity
import HZFormalization.InsertionTruncationProjectivity
import HZFormalization.OreTowerVectorLiftInduction

/-! # The projective numerator intersections and vector lifting in the rational Ore tower -/

namespace HZFormalization

open scoped Ordinal

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule successorIntersectionModule

/-- Every numerator intersection in the insertion filtration is projective and countably generated. -/
theorem insertionTruncationIntersection_projective_countablyGenerated_rational
    (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V] [Countable V] (n : ℕ) :
    let P : Submodule (OreTowerGroupAlgebra C.successor)
        (InsertionModule C V ⧸ insertionSuccessorFiltration C V (n + 1)) :=
      insertionTruncationNumerator C V n ⊓ insertionTruncationKernel C V n
    Module.Projective (OreTowerGroupAlgebra C) P ∧ CountablyGeneratedModule (OreTowerGroupAlgebra C) P :=
  insertionTruncationIntersection_projective_countablyGenerated_all C V
    (insertionPartialGradeSubmodule C V) (mem_insertionPartialGradeSubmodule C V)
    (insertionPartialGradeSubmodule_projective C V) (fun i => insertionPartialGradeSubmodule_countable C V i) n

/-- Corollary 6.15 at every stage of the concrete rational Ore tower. -/
theorem rationalOreTower_vectorLiftProperty {G E : Type} [Group G] [Group E] {η : G →* E}
    (hη : IsHZMap η) (ζ : G →* Multiplicative ℤ) (k : ℕ) :
    OreTowerVectorLiftProperty (rationalOreTower k) (rationalOreTowerCyclicInclusion k) η ζ
      ((ω : Ordinal.{v}) ^ (↑(k + 1) : Ordinal.{v})) := by
  apply rationalOreTower_vectorLiftProperty_of_numeratorIntersections hη ζ _ k
  intro C V _ _ hV n
  letI := hV
  exact insertionTruncationIntersection_projective_countablyGenerated_rational C V n

end
end HZFormalization
