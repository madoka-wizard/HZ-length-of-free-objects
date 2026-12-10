import HZFormalization.PartialCoordinateProjectivity
import HZFormalization.FiniteGroupAveraging

/-! # Invariants of the partial-coordinate fraction algebra -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

attribute [local instance] groupPowerOreSet partialCoordinateDiagonalModule

variable (G I : Type u) [Group G] [IsSolvable G] [UniqueProds G]
  [DecidableEq I] [Nontrivial I] [OreSet (MonoidAlgebra ℚ G)⁰]

local notation "S" => MonoidAlgebra ℚ G
local notation "U" => MonoidAlgebra ℚ (I → G)
local notation "D" => GroupPowerFraction G I
local notation "K" => groupPowerPartialSubalgebra G I
local notation "N" => oreFractionNumerator U

/-- The diagonal group algebra homomorphism into the full fraction algebra. -/
def diagonalIntoPowerAlgHom : S →ₐ[ℚ] D :=
  (K).val.comp (partialCoordinateDiagonalAlgebraMap G I)

theorem diagonalIntoPowerAlgHom_apply (a : S) :
    diagonalIntoPowerAlgHom G I a = N (groupPowerDiagonalGroupAlgebraMap G I a) := rfl

@[simp] theorem diagonalIntoPowerAlgHom_of (g : G) :
    diagonalIntoPowerAlgHom G I (MonoidAlgebra.of ℚ G g) =
      (groupAlgebraOreUnit (I → G) (fun _ => g) : D) := by
  rw [diagonalIntoPowerAlgHom_apply, groupPowerDiagonalGroupAlgebraMap_of]
  rfl

omit [IsSolvable G] [UniqueProds G] [DecidableEq I] [Nontrivial I] [OreSet S⁰] in
private theorem coordinateExtend_perm_constant (e : Equiv.Perm I) (g : G) :
    coordinateExtend e.toEmbedding (fun _ => g) = fun _ => g := by
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  exact coordinateExtend_apply e.toEmbedding (fun _ => g) i

theorem groupPowerFractionPerm_diagonal (e : Equiv.Perm I) (a : S) :
    groupPowerFractionAlgHom G e.toEmbedding (diagonalIntoPowerAlgHom G I a) =
      diagonalIntoPowerAlgHom G I a := by
  have h : (groupPowerFractionAlgHom G e.toEmbedding).comp (diagonalIntoPowerAlgHom G I) =
      diagonalIntoPowerAlgHom G I := by
    apply MonoidAlgebra.algHom_ext
    intro g
    change groupPowerFractionAlgHom G e.toEmbedding
      (diagonalIntoPowerAlgHom G I (MonoidAlgebra.of ℚ G g)) =
        diagonalIntoPowerAlgHom G I (MonoidAlgebra.of ℚ G g)
    rw [diagonalIntoPowerAlgHom_of]
    have he := congrArg Units.val
      (groupPowerFractionMap_unit G e.toEmbedding (fun _ => g))
    rw [coordinateExtend_perm_constant] at he
    exact he
  exact DFunLike.congr_fun h a

/-- A permutation of the coordinates acts on the partial fraction algebra over the diagonal ring. -/
def partialCoordinatePermute (e : Equiv.Perm I) : Module.End S K where
  toFun x := ⟨groupPowerFractionAlgHom G e.toEmbedding (x : D),
    groupPowerPartialSubalgebra_preserved G e.toEmbedding x.property⟩
  map_add' x y := Subtype.ext (map_add (groupPowerFractionAlgHom G e.toEmbedding) (x : D) (y : D))
  map_smul' a x := by
    apply Subtype.ext
    change groupPowerFractionAlgHom G e.toEmbedding (diagonalIntoPowerAlgHom G I a * (x : D)) =
      diagonalIntoPowerAlgHom G I a * groupPowerFractionAlgHom G e.toEmbedding (x : D)
    rw [map_mul, groupPowerFractionPerm_diagonal]

@[simp] theorem partialCoordinatePermute_val (e : Equiv.Perm I) (x : K) :
    (partialCoordinatePermute G I e x : D) = groupPowerFractionAlgHom G e.toEmbedding (x : D) := rfl

/-- The full permutation action on the partial fraction algebra. -/
def partialCoordinatePermAction : Equiv.Perm I →* Module.End S K where
  toFun := partialCoordinatePermute G I
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change groupPowerFractionMap G (Function.Embedding.refl I) (x : D) = (x : D)
    exact DFunLike.congr_fun (groupPowerFractionMap_refl G) (x : D)
  map_mul' e f := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change groupPowerFractionMap G (f.toEmbedding.trans e.toEmbedding) (x : D) =
      groupPowerFractionMap G e.toEmbedding (groupPowerFractionMap G f.toEmbedding (x : D))
    exact DFunLike.congr_fun (groupPowerFractionMap_trans G f.toEmbedding e.toEmbedding) (x : D)

variable {H : Type*} [Group H] [Fintype H]

/-- The diagonal submodule of the partial algebra fixed by the specified permutations. -/
def partialCoordinateFixedSubmodule (π : H →* Equiv.Perm I) : Submodule S K :=
  finiteGroupFixedSubmodule ((partialCoordinatePermAction G I).comp π)

omit [Fintype H] in
theorem mem_partialCoordinateFixedSubmodule (π : H →* Equiv.Perm I) (x : K) :
    x ∈ partialCoordinateFixedSubmodule G I π ↔
      ∀ h, groupPowerFractionAlgHom G (π h).toEmbedding (x : D) = (x : D) :=
  ⟨fun h g => congrArg Subtype.val (h g), fun h g => Subtype.ext (h g)⟩

/-- The invariant partial-coordinate algebra is projective as a diagonal module. -/
theorem partialCoordinateFixed_projective [Finite I] [Countable G] (π : H →* Equiv.Perm I) :
    Module.Projective S (partialCoordinateFixedSubmodule G I π) := by
  letI := partialCoordinate_projective G I
  exact projective_finiteGroupFixedSubmodule ((partialCoordinatePermAction G I).comp π)

omit [Fintype H] in
theorem partialCoordinateFixed_countable [Finite I] [Countable G] (π : H →* Equiv.Perm I) :
    Countable (partialCoordinateFixedSubmodule G I π) := by
  letI := countable_partialCoordinateLocalization G I
  letI : Countable K := (partialCoordinateLocalizationEquiv G I).surjective.countable
  exact Subtype.val_injective.countable

omit [Fintype H] in
theorem partialCoordinateFixed_countably_generated [Finite I] [Countable G]
    (π : H →* Equiv.Perm I) :
    ∃ T : Set (partialCoordinateFixedSubmodule G I π), T.Countable ∧ Submodule.span S T = ⊤ := by
  letI := partialCoordinateFixed_countable G I π
  exact ⟨Set.univ, Set.countable_univ, Submodule.span_univ⟩

end
end HZFormalization
