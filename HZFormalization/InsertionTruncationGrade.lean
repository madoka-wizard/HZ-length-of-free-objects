import HZFormalization.InsertionFiltrationComplete
import HZFormalization.InsertionDiagonalDivision
import HZFormalization.SemidirectGroupAlgebraCoinvariants

/-! # The coefficient kernel of successive insertion truncations -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 750000
attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule insertionGradeDivisionModule

variable (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V]

local notation "S" => MonoidAlgebra ℚ C.carrier
local notation "T" => MonoidAlgebra ℚ C.successor.carrier
local notation "F" => insertionSuccessorFiltration C V
local notation "M" => InsertionModule C V
local notation "W" => InsertionGrade C V

/-- The kernel of the projection from one truncation to the preceding one. -/
def insertionTruncationKernel (n : ℕ) : Submodule T (M ⧸ F (n + 1)) :=
  (Submodule.factor (insertionSuccessorFiltration_antitone C V (Nat.le_succ n))).ker

theorem mem_insertionTruncationKernel_mkQ (n : ℕ) (x : M) :
    (F (n + 1)).mkQ x ∈ insertionTruncationKernel C V n ↔ x ∈ F n := by
  change Submodule.factor _ ((F (n + 1)).mkQ x) = 0 ↔ _
  rw [Submodule.factor_mk]
  exact Submodule.Quotient.mk_eq_zero _

/-- Evaluation at the highest retained degree. -/
def insertionTruncationCoordinate (n : ℕ) : (M ⧸ F (n + 1)) →+ W n :=
  QuotientAddGroup.lift (F (n + 1)).toAddSubgroup
    { toFun := fun x : M => x n, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ hx => hx n (Nat.lt_succ_self n))

@[simp] theorem insertionTruncationCoordinate_mkQ (n : ℕ) (x : M) :
    insertionTruncationCoordinate C V n ((F (n + 1)).mkQ x) = x n := rfl

/-- The transition kernel is the actual homogeneous grade. -/
def insertionTruncationKernelEquiv (n : ℕ) : insertionTruncationKernel C V n ≃+ W n := by
  let f := (insertionTruncationCoordinate C V n).comp (insertionTruncationKernel C V n).subtype.toAddMonoidHom
  refine AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx⟩ := (F (n + 1)).mkQ_surjective y.val
    have hlow := (mem_insertionTruncationKernel_mkQ C V n x).mp (hx.symm ▸ y.property)
    have hn : x n = 0 := by
      change insertionTruncationCoordinate C V n y.val = 0 at hy
      rw [← hx, insertionTruncationCoordinate_mkQ] at hy
      exact hy
    apply Subtype.ext
    rw [← hx]
    exact (Submodule.Quotient.mk_eq_zero (F (n + 1))).mpr fun k hk => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · exact hlow k h
      · exact hn
  · intro y
    let x : M := Pi.single n y
    have hlow : x ∈ F n := fun k hk => Pi.single_eq_of_ne hk.ne y
    refine ⟨⟨(F (n + 1)).mkQ x, (mem_insertionTruncationKernel_mkQ C V n x).mpr hlow⟩, ?_⟩
    change insertionTruncationCoordinate C V n ((F (n + 1)).mkQ x) = y
    rw [insertionTruncationCoordinate_mkQ]
    exact Pi.single_eq_same n y

@[simp] theorem insertionTruncationKernelEquiv_apply (n : ℕ) (x : insertionTruncationKernel C V n) :
    insertionTruncationKernelEquiv C V n x = insertionTruncationCoordinate C V n x.val := rfl

/-- The predecessor algebra representation on the degree space, via its Ore fractions. -/
def insertionGradeNumeratorRepresentation (n : ℕ) : S →ₐ[ℚ] Module.End ℚ (W n) :=
  (insertionDiagonalDivisionGrade C V n).comp
    { oreFractionNumerator S with commutes' := (oreFractionNumerator S).map_rat_algebraMap }

def insertionPredecessorAlgebraProjection : T →ₐ[ℚ] S :=
  semidirectGroupAlgebraProjection (divisionSuccessorAction C.fractionUnits)

local notation "πS" => insertionPredecessorAlgebraProjection C

/-- On a filtered element, the highest retained coordinate is acted on through the predecessor. -/
theorem insertionSuccessorRepresentation_grade_apply (n : ℕ) (a : T) (x : M) (hx : x ∈ F n) :
    insertionSuccessorRepresentation C V a x n =
      insertionGradeNumeratorRepresentation C V n (πS a) (x n) := by
  induction a using MonoidAlgebra.induction_on with
  | hM b =>
    have hp : πS (MonoidAlgebra.of ℚ C.successor.carrier b) = MonoidAlgebra.of ℚ C.carrier b.right :=
      semidirectGroupAlgebraProjection_of (divisionSuccessorAction C.fractionUnits) b
    rw [hp]
    change (MonoidAlgebra.lift ℚ (Module.End ℚ M) C.successor.carrier _) (MonoidAlgebra.of ℚ _ b) x n =
      insertionDiagonalDivisionGrade C V n (C.fractionUnits b.right : C.Fraction) (x n)
    rw [MonoidAlgebra.lift_of, insertionDiagonalDivisionGrade_unit]
    exact insertionSuccessorAction_grade_apply C V b hx
  | hadd a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, ha, hb]
  | hsmul q a ha =>
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, ha]

/-- The fraction-vector-space structure on the transition kernel. -/
@[implicit_reducible]
def insertionTruncationKernelDivisionModule (n : ℕ) : Module C.Fraction (insertionTruncationKernel C V n) :=
  (insertionTruncationKernelEquiv C V n).module C.Fraction

theorem insertionTruncationKernel_smul (n : ℕ) (a : T) (x : insertionTruncationKernel C V n) :
    letI := insertionTruncationKernelDivisionModule C V n
    a • x = (oreFractionNumerator S (πS a) : C.Fraction) • x := by
  letI := insertionTruncationKernelDivisionModule C V n
  let e := (insertionTruncationKernelEquiv C V n).linearEquiv C.Fraction
  apply e.injective
  rw [e.map_smul]
  obtain ⟨y, hy⟩ := (F (n + 1)).mkQ_surjective x.val
  have hlow := (mem_insertionTruncationKernel_mkQ C V n y).mp (hy.symm ▸ x.property)
  have he : insertionTruncationKernelEquiv C V n x = y n := by
    rw [insertionTruncationKernelEquiv_apply, ← hy, insertionTruncationCoordinate_mkQ]
  change insertionTruncationCoordinate C V n (a • x.val) =
    (oreFractionNumerator S (πS a) : C.Fraction) • insertionTruncationKernelEquiv C V n x
  rw [he, ← hy, ← map_smul, insertionTruncationCoordinate_mkQ]
  exact insertionSuccessorRepresentation_grade_apply C V n a y hlow

end
end HZFormalization
