import HZFormalization.PartialCoordinateInvariants
import HZFormalization.InsertionPartialCoefficients

/-! # The projective fixed module model of the partial insertion coefficients -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

set_option maxHeartbeats 500000

attribute [local instance] OreTowerStage.oreSet

/-- Permute the positive coordinates while fixing the distinguished coordinate. -/
def insertionIndexPerm (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (InsertionIndices n) where
  toFun := Equiv.optionCongr
  map_one' := by apply Equiv.ext; intro x; cases x <;> rfl
  map_mul' _ _ := by apply Equiv.ext; intro x; cases x <;> rfl

local instance positiveInsertionIndicesNontrivial (n : ℕ) : Nontrivial (InsertionIndices (n + 1)) :=
  ⟨⟨none, some 0, by simp⟩⟩

variable (C : OreTowerStage.{0})

/-- The degree `n + 1` partial coefficients as a submodule of the partial fraction algebra. -/
def insertionPartialInvariantModel (n : ℕ) :=
  partialCoordinateFixedSubmodule C.carrier (InsertionIndices (n + 1)) (insertionIndexPerm (n + 1))

theorem insertionPartialInvariantModel_projective (n : ℕ) :
    Module.Projective (MonoidAlgebra ℚ C.carrier) (insertionPartialInvariantModel C n) :=
  partialCoordinateFixed_projective C.carrier (InsertionIndices (n + 1)) (insertionIndexPerm (n + 1))

theorem insertionPartialInvariantModel_countable (n : ℕ) : Countable (insertionPartialInvariantModel C n) :=
  partialCoordinateFixed_countable C.carrier (InsertionIndices (n + 1)) (insertionIndexPerm (n + 1))

theorem insertionPartialInvariantModel_countably_generated (n : ℕ) :
    ∃ T : Set (insertionPartialInvariantModel C n), T.Countable ∧
      Submodule.span (MonoidAlgebra ℚ C.carrier) T = ⊤ :=
  partialCoordinateFixed_countably_generated C.carrier (InsertionIndices (n + 1)) (insertionIndexPerm (n + 1))

/-- Both models have the same coefficients, with their two membership predicates nested in opposite order. -/
def insertionPartialInvariantModelEquiv (n : ℕ) :
    insertionPartialCoefficientAlgebra C (n + 1) ≃ insertionPartialInvariantModel C n where
  toFun x := ⟨⟨x.val.val, x.property⟩,
    (mem_partialCoordinateFixedSubmodule C.carrier (InsertionIndices (n + 1)) _ _).mpr x.val.property⟩
  invFun y := by
    let π := insertionIndexPerm (n + 1)
    change ↥(partialCoordinateFixedSubmodule C.carrier (InsertionIndices (n + 1)) π) at y
    have h := (mem_partialCoordinateFixedSubmodule C.carrier (InsertionIndices (n + 1)) π y.val).mp y.property
    refine ⟨⟨y.val.val, ?_⟩, y.val.property⟩
    intro e
    change groupPowerFractionAlgHom C.carrier (π e).toEmbedding y.val.val = y.val.val
    exact h e
  left_inv _ := rfl
  right_inv _ := rfl

end
end HZFormalization
