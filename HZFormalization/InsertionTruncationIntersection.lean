import HZFormalization.InsertionTruncationGrade
import HZFormalization.InsertionTruncationNumerator
import HZFormalization.OreSuccessorKernelAction

/-! # The numerator part of a successive insertion truncation kernel -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule successorIntersectionModule

variable (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V]

local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor
local notation "F" => insertionSuccessorFiltration C V
local notation "M" => InsertionModule C V
local notation "L" n => insertionTruncationNumerator C V n
local notation "K" n => insertionTruncationKernel C V n

/-- The degree-zero numerator and the positive-degree partial-coordinate spaces. -/
def insertionNumeratorGrade : (n : ℕ) → Submodule ℚ (InsertionGrade C V n)
  | 0 => insertionBaseGrade C V
  | n + 1 => insertionPartialGrade C V (n + 1)

theorem mem_insertionTruncationNumerator_iff (n : ℕ) (q : M ⧸ F (n + 1)) :
    q ∈ (L n) ↔ insertionTruncationCoordinate C V n q ∈ insertionNumeratorGrade C V n := by
  obtain ⟨x, hx⟩ := (F (n + 1)).mkQ_surjective q
  constructor
  · intro h
    cases n with
    | zero =>
      obtain ⟨y, hy, rfl⟩ := h
      exact hy
    | succ n =>
      obtain ⟨y, hy, rfl⟩ := h
      exact hy
  · intro h
    rw [← hx, insertionTruncationCoordinate_mkQ] at h
    cases n with
    | zero => exact ⟨x, h, hx⟩
    | succ n => exact ⟨x, h, hx⟩

/-- The numerator intersection identifies with the actual homogeneous numerator grade. -/
def insertionTruncationIntersectionEquiv (n : ℕ) :
    ((L n) ⊓ (K n) : Submodule T (M ⧸ F (n + 1))) ≃+ insertionNumeratorGrade C V n := by
  let i : ((L n) ⊓ (K n) : Submodule T (M ⧸ F (n + 1))) →+ (K n) :=
    { toFun := fun x => ⟨x.val, x.property.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let e := insertionTruncationKernelEquiv C V n
  let f : ((L n) ⊓ (K n) : Submodule T (M ⧸ F (n + 1))) →+ insertionNumeratorGrade C V n :=
    { toFun := fun x => ⟨e (i x), (mem_insertionTruncationNumerator_iff C V n x.val).mp x.property.1⟩
      map_zero' := Subtype.ext (map_zero (e.toAddMonoidHom.comp i))
      map_add' := fun x y => Subtype.ext (map_add (e.toAddMonoidHom.comp i) x y) }
  refine AddEquiv.ofBijective f ⟨fun x y h => ?_, fun y => ?_⟩
  · apply Subtype.ext
    exact congrArg (fun t : K n => t.val) (e.injective (congrArg Subtype.val h))
  · let x := e.symm y.val
    have hL : x.val ∈ (L n) := (mem_insertionTruncationNumerator_iff C V n x.val).mpr (by
      change e (e.symm y.val) ∈ insertionNumeratorGrade C V n
      rw [e.apply_symm_apply]
      exact y.property)
    exact ⟨⟨x.val, hL, x.property⟩, Subtype.ext (e.apply_symm_apply y.val)⟩

theorem insertionTruncationIntersectionEquiv_apply (n : ℕ)
    (x : ((L n) ⊓ (K n) : Submodule T (M ⧸ F (n + 1)))) :
    (insertionTruncationIntersectionEquiv C V n x).val = insertionTruncationCoordinate C V n x.val :=
  rfl

local notation "ιS" => semidirectGroupAlgebraInclusion (divisionSuccessorAction C.fractionUnits)

/-- The identification of the numerator grade intertwines the predecessor-algebra action. -/
theorem insertionTruncationIntersectionEquiv_smul (n : ℕ) (a : S)
    (x : ((L n) ⊓ (K n) : Submodule T (M ⧸ F (n + 1)))) :
    (insertionTruncationIntersectionEquiv C V n (a • x)).val =
      insertionGradeNumeratorRepresentation C V n a (insertionTruncationIntersectionEquiv C V n x).val := by
  obtain ⟨y, hy⟩ := (F (n + 1)).mkQ_surjective x.val
  have hlow := (mem_insertionTruncationKernel_mkQ C V n y).mp (hy.symm ▸ x.property.2)
  simp only [insertionTruncationIntersectionEquiv_apply]
  change insertionTruncationCoordinate C V n ((ιS a : T) • x.val) = _
  rw [← hy, ← (F (n + 1)).mkQ.map_smul (ιS a : T) y,
    insertionTruncationCoordinate_mkQ, insertionTruncationCoordinate_mkQ]
  change insertionSuccessorRepresentation C V (ιS a) y n = _
  have hp : insertionPredecessorAlgebraProjection C (ιS a) = a :=
    oreSuccessor_groupAlgebraProjection_inclusion C a
  exact (insertionSuccessorRepresentation_grade_apply C V n (ιS a) y hlow).trans
    (congrArg (fun b : S => insertionGradeNumeratorRepresentation C V n b (y n)) hp)

/-- The same identification is linear for the induced diagonal action on the numerator grade. -/
def insertionTruncationIntersectionLinearEquiv (n : ℕ)
    [Module S (InsertionGrade C V n)] (P : Submodule S (InsertionGrade C V n))
    (hP : ∀ x : InsertionGrade C V n, x ∈ P ↔ x ∈ insertionNumeratorGrade C V n)
    (hsmul : ∀ (a : S) (x : InsertionGrade C V n), a • x =
      insertionGradeNumeratorRepresentation C V n a x) :
    ((L n) ⊓ (K n) : Submodule T (M ⧸ F (n + 1))) ≃ₗ[S] P := by
  let e : insertionNumeratorGrade C V n ≃+ P :=
    { toFun := fun x => ⟨x.val, (hP x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val, (hP x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact {
    toAddEquiv := (insertionTruncationIntersectionEquiv C V n).trans e
    map_smul' := fun a x => Subtype.ext
      ((insertionTruncationIntersectionEquiv_smul C V n a x).trans (hsmul a _).symm) }

/-- Transfer projectivity and countable generation from the actual grade to the truncation kernel. -/
theorem insertionTruncationIntersection_projective_countablyGenerated (n : ℕ)
    [Module S (InsertionGrade C V n)] (P : Submodule S (InsertionGrade C V n))
    (hP : ∀ x : InsertionGrade C V n, x ∈ P ↔ x ∈ insertionNumeratorGrade C V n)
    (hsmul : ∀ (a : S) (x : InsertionGrade C V n), a • x =
      insertionGradeNumeratorRepresentation C V n a x)
    (hproj : Module.Projective S P) (hcount : Countable P) :
    Module.Projective S ((L n) ⊓ (K n) : Submodule T (M ⧸ F (n + 1))) ∧
      CountablyGeneratedModule S ((L n) ⊓ (K n) : Submodule T (M ⧸ F (n + 1))) := by
  let e := insertionTruncationIntersectionLinearEquiv C V n P hP hsmul
  refine ⟨?_, ?_⟩
  · letI := hproj
    exact Module.Projective.of_equiv' e.symm
  · letI := hcount
    letI := e.injective.countable
    exact ⟨Set.univ, Set.countable_univ, Submodule.span_univ⟩

end
end HZFormalization
