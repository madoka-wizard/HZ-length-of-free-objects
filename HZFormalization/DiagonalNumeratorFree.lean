import HZFormalization.PartialCoordinateRetractions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # The numerator group algebra is free for the diagonal action -/

namespace HZFormalization

noncomputable section

variable (G : Type*) [Group G] (I : Type*)

/-- Restriction of the left regular module to the diagonal group algebra. -/
@[implicit_reducible]
def diagonalNumeratorModule : Module (MonoidAlgebra ℚ G) (MonoidAlgebra ℚ (I → G)) :=
  Module.compHom _ (groupPowerDiagonalGroupAlgebraMap G I).toRingHom

attribute [local instance] diagonalNumeratorModule

private def emptyCoordinates : Empty ↪ I :=
  ⟨Empty.elim, fun x => x.elim⟩

private theorem emptyCoordinates_missing (i : I) : i ∉ Set.range (emptyCoordinates I) := by
  rintro ⟨x, _⟩
  exact x.elim

/-- The orbit coordinates obtained by normalizing one coordinate. -/
abbrev DiagonalOrbitCoordinates (i : I) :=
  DiagonalCoordinateRemainder (emptyCoordinates I) i → G

private def diagonalNumeratorTupleEquiv (i : I) : (I → G) ≃ DiagonalOrbitCoordinates G I i × G :=
  (diagonalCoordinateSplit (G := G) (emptyCoordinates I) i (emptyCoordinates_missing I i)).trans
    { toFun := fun x => (x.1.2, x.1.1)
      invFun := fun y => ((y.2, y.1), fun x => x.elim)
      left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }

private theorem diagonalNumeratorTupleEquiv_left (i : I) (g : G) (x : I → G) :
    diagonalNumeratorTupleEquiv G I i ((fun _ => g) * x) =
      ((diagonalNumeratorTupleEquiv G I i x).1, g * (diagonalNumeratorTupleEquiv G I i x).2) :=
  congrArg (fun z => (z.1.2, z.1.1))
    (diagonalCoordinateSplit_left (emptyCoordinates I) i (emptyCoordinates_missing I i) g x)

private def diagonalNumeratorRatEquiv (i : I) :
    MonoidAlgebra ℚ (I → G) ≃ₗ[ℚ] DiagonalOrbitCoordinates G I i →₀ MonoidAlgebra ℚ G :=
  (Finsupp.domLCongr (diagonalNumeratorTupleEquiv G I i)).trans (Finsupp.curryLinearEquiv ℚ)

private theorem diagonalNumeratorRatEquiv_of (i : I) (x : I → G) :
    diagonalNumeratorRatEquiv G I i (MonoidAlgebra.of ℚ (I → G) x) =
      Finsupp.single (diagonalNumeratorTupleEquiv G I i x).1
        (MonoidAlgebra.of ℚ G (diagonalNumeratorTupleEquiv G I i x).2) := by
  change (Finsupp.curryLinearEquiv ℚ) ((Finsupp.domLCongr (diagonalNumeratorTupleEquiv G I i))
    (Finsupp.single x (1 : ℚ))) = _
  rw [Finsupp.domLCongr_single]
  exact Finsupp.curry_single _ _

private theorem diagonalNumeratorRatEquiv_left (i : I) (a : MonoidAlgebra ℚ G)
    (x : MonoidAlgebra ℚ (I → G)) :
    diagonalNumeratorRatEquiv G I i (groupPowerDiagonalGroupAlgebraMap G I a * x) =
      a • diagonalNumeratorRatEquiv G I i x := by
  induction a using MonoidAlgebra.induction_on with
  | hM g =>
    rw [groupPowerDiagonalGroupAlgebraMap_of]
    induction x using MonoidAlgebra.induction_on with
    | hM x =>
      rw [← map_mul (MonoidAlgebra.of ℚ (I → G)), diagonalNumeratorRatEquiv_of,
        diagonalNumeratorRatEquiv_of, diagonalNumeratorTupleEquiv_left, Finsupp.smul_single,
        map_mul (MonoidAlgebra.of ℚ G)]
      rfl
    | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add]
    | hsmul q x hx => rw [mul_smul_comm, map_smul, hx, map_smul, smul_comm]
  | hadd a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_smul]
  | hsmul q a ha => rw [map_smul, smul_mul_assoc, map_smul, ha, smul_assoc]

/-- A diagonal-linear coordinate basis of the full numerator group algebra. -/
def diagonalNumeratorEquiv (i : I) :
    MonoidAlgebra ℚ (I → G) ≃ₗ[MonoidAlgebra ℚ G] DiagonalOrbitCoordinates G I i →₀ MonoidAlgebra ℚ G :=
  { (diagonalNumeratorRatEquiv G I i).toAddEquiv with
    map_smul' := diagonalNumeratorRatEquiv_left G I i }

theorem diagonalNumerator_free (i : I) :
    Module.Free (MonoidAlgebra ℚ G) (MonoidAlgebra ℚ (I → G)) :=
  Module.Free.of_basis (Module.Basis.ofRepr (diagonalNumeratorEquiv G I i))

end
end HZFormalization
