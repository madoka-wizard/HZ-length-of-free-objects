import HZFormalization.InsertionDiagonalGrading

/-! # Division-ring scalars on the homogeneous insertion grades -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

attribute [local instance] OreTowerStage.oreSet groupPowerOreSet

variable (C : OreTowerStage.{0})

private def diagonalTuple (n : ℕ) : C.carrier →* (InsertionIndices n → C.carrier) where
  toFun g _ := g
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem diagonalTuple_injective (n : ℕ) : Function.Injective (diagonalTuple C n) :=
  fun _ _ h => congrFun h none

private theorem coordinateExtend_diagonalTuple (n : ℕ) (e : Equiv.Perm (Fin n)) :
    (coordinateExtend e.optionCongr.toEmbedding).comp (diagonalTuple C n) = diagonalTuple C n := by
  apply MonoidHom.ext
  intro g
  funext j
  obtain ⟨i, rfl⟩ := e.optionCongr.surjective j
  exact coordinateExtend_apply e.optionCongr.toEmbedding (fun _ => g) i

/-- The Ore fraction embedding induced by the diagonal group homomorphism. -/
def insertionDiagonalFraction (n : ℕ) : C.Fraction →+* InsertionFraction C n :=
  groupAlgebraOreMap (diagonalTuple C n) (diagonalTuple_injective C n)

theorem insertionDiagonalFraction_mem_symmetric (n : ℕ) (p : C.Fraction) :
    insertionDiagonalFraction C n p ∈ symmetricInsertionFraction C n := by
  intro e
  let f := diagonalTuple C n
  let g := coordinateExtend (G := C.carrier) e.optionCongr.toEmbedding
  have hf := diagonalTuple_injective C n
  have hg := coordinateExtend_injective (G := C.carrier) e.optionCongr.toEmbedding
  have h : (groupAlgebraOreMap g hg).comp (groupAlgebraOreMap f hf) = groupAlgebraOreMap f hf := by
    rw [← groupAlgebraOreMap_comp]
    congr 1
    exact coordinateExtend_diagonalTuple C n e
  exact DFunLike.congr_fun h p

/-- The diagonal embedding with codomain restricted to invariant coefficients. -/
def symmetricInsertionDiagonalFraction (n : ℕ) : C.Fraction →ₐ[ℚ] symmetricInsertionFraction C n :=
  ({ insertionDiagonalFraction C n with
    commutes' := (insertionDiagonalFraction C n).map_rat_algebraMap } :
      C.Fraction →ₐ[ℚ] InsertionFraction C n).codRestrict (symmetricInsertionFraction C n)
    (insertionDiagonalFraction_mem_symmetric C n)

@[simp] theorem symmetricInsertionDiagonalFraction_unit (n : ℕ) (g : C.carrier) :
    symmetricInsertionDiagonalFraction C n (C.fractionUnits g : C.Fraction) =
      symmetricInsertionDiagonal C n g := by
  apply Subtype.ext
  exact congrArg Units.val (groupAlgebraOreMap_unit (diagonalTuple C n) (diagonalTuple_injective C n) g)

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- Division-ring multiplication on each homogeneous grade, extending the diagonal group action. -/
def insertionDiagonalDivisionGrade (n : ℕ) : C.Fraction →ₐ[ℚ] Module.End ℚ (InsertionGrade C V n) :=
  (Module.End.rTensorAlgHom ℚ (symmetricInsertionFraction C n) V).comp
    ((Algebra.lmul ℚ (symmetricInsertionFraction C n)).comp (symmetricInsertionDiagonalFraction C n))

theorem insertionDiagonalDivisionGrade_unit (n : ℕ) (g : C.carrier) :
    insertionDiagonalDivisionGrade C V n (C.fractionUnits g : C.Fraction) =
      insertionDiagonalGradeAction C V n g := by
  unfold insertionDiagonalDivisionGrade insertionDiagonalGradeAction
  exact congrArg
    (fun x => Module.End.rTensorAlgHom ℚ (symmetricInsertionFraction C n) V (Algebra.lmul ℚ _ x))
    (symmetricInsertionDiagonalFraction_unit C n g)

/-- The left vector-space structure over the Ore fraction division ring on the grade. -/
@[implicit_reducible]
def insertionGradeDivisionModule (n : ℕ) : Module C.Fraction (InsertionGrade C V n) :=
  Module.compHom _ (insertionDiagonalDivisionGrade C V n).toRingHom

end
end HZFormalization
