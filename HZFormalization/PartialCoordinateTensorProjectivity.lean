import HZFormalization.PartialCoordinateInvariants
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Projective tensor modules from invariant partial-coordinate coefficients -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors
open OreLocalization

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

attribute [local instance] groupPowerOreSet partialCoordinateDiagonalModule

variable (G I : Type u) [Group G] [IsSolvable G] [UniqueProds G]
  [DecidableEq I] [Nontrivial I] [OreSet (MonoidAlgebra ℚ G)⁰]

local notation "S" => MonoidAlgebra ℚ G
local notation "D" => GroupPowerFraction G I
local notation "K" => groupPowerPartialSubalgebra G I

/-- The rational and diagonal group-algebra scalar actions are compatible. -/
theorem partialCoordinateDiagonalTower : IsScalarTower ℚ S K := by
  constructor
  intro q a x
  apply Subtype.ext
  change diagonalIntoPowerAlgHom G I (q • a) * (x : D) = q • (diagonalIntoPowerAlgHom G I a * (x : D))
  rw [map_smul, smul_mul_assoc]

attribute [local instance] partialCoordinateDiagonalTower

variable {H : Type*} [Group H] [Fintype H] (π : H →* Equiv.Perm I)
variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- Tensoring the finite permutation invariants with a rational vector space preserves projectivity. -/
theorem partialCoordinateFixed_tensor_projective [Finite I] [Countable G] :
    Module.Projective S (↥(partialCoordinateFixedSubmodule G I π) ⊗[ℚ] V) := by
  letI : Module.Projective S (partialCoordinateFixedSubmodule G I π) := partialCoordinateFixed_projective G I π
  infer_instance

end
end HZFormalization
