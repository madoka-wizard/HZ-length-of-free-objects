import HZFormalization.InsertionBaseGradeProjectivity
import HZFormalization.InsertionTruncationIntersection

/-! # Projectivity of insertion truncation intersections from the numerator grades -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule
  successorIntersectionModule insertionGradeNumeratorModule

variable (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V]

local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor
local notation "M" => InsertionModule C V
local notation "F" => insertionSuccessorFiltration C V
local notation "W" => InsertionGrade C V
local notation "I" n => (insertionTruncationNumerator C V n ⊓ insertionTruncationKernel C V n :
  Submodule T (M ⧸ F (n + 1)))

/-- The actual degree-zero intersection is projective and countably generated. -/
theorem insertionTruncationIntersection_zero_projective_countablyGenerated [Countable V] :
    Module.Projective S (I 0) ∧ CountablyGeneratedModule S (I 0) :=
  insertionTruncationIntersection_projective_countablyGenerated C V 0
    (insertionBaseGradeSubmodule C V) (mem_insertionBaseGradeSubmodule C V) (fun _ _ => rfl)
    (insertionBaseGradeSubmodule_projective C V) (insertionBaseGradeSubmodule_countable C V)

/-- Combine the degree-zero and positive-degree numerator models into the filtration-layer
projectivity and countable generation needed by the lifting lemmas. -/
theorem insertionTruncationIntersection_projective_countablyGenerated_all [Countable V]
    (P : ∀ n : ℕ, Submodule S (W (n + 1)))
    (hP : ∀ (n : ℕ) (x : W (n + 1)), x ∈ P n ↔ x ∈ insertionPartialGrade C V (n + 1))
    (hprojective : ∀ n, Module.Projective S (P n)) (hcountable : ∀ n, Countable (P n))
    (n : ℕ) : Module.Projective S (I n) ∧ CountablyGeneratedModule S (I n) := by
  cases n with
  | zero => exact insertionTruncationIntersection_zero_projective_countablyGenerated C V
  | succ n =>
    exact insertionTruncationIntersection_projective_countablyGenerated C V (n + 1)
      (P n) (hP n) (fun _ _ => rfl) (hprojective n) (hcountable n)

end
end HZFormalization
