import HZFormalization.GradedProductExponential
import HZFormalization.InsertionDiagonalGrading
import HZFormalization.InsertionLinearity

/-! # The exponential action of the successor group on the insertion module -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

variable (C : OreTowerStage.{0}) (V : Type*) [AddCommGroup V] [Module ℚ V]

theorem insertionOperator_raises (p : C.Fraction) :
    GradedExponential.Raises (InsertionGrade C V) (insertionOperator C V p) :=
  fun _ _ hx => insertionOperator_mem_filtration C V p hx

/-- The exponential action of the additive lamp group. -/
def insertionExpAction : Multiplicative C.Fraction →* Module.End ℚ (InsertionModule C V) where
  toFun p := GradedExponential.exp (InsertionGrade C V) (insertionOperator C V p.toAdd)
  map_one' := by
    change GradedExponential.exp (InsertionGrade C V) (insertionLinearFamily C V 0) = 1
    rw [map_zero, GradedExponential.exp_zero]
  map_mul' p q := by
    change GradedExponential.exp (InsertionGrade C V) (insertionLinearFamily C V (p.toAdd + q.toAdd)) =
      GradedExponential.exp (InsertionGrade C V) (insertionOperator C V p.toAdd) *
        GradedExponential.exp (InsertionGrade C V) (insertionOperator C V q.toAdd)
    rw [map_add]
    exact GradedExponential.exp_add_of_commute (InsertionGrade C V)
      (insertionOperator_raises C V p.toAdd) (insertionOperator_raises C V q.toAdd)
      (insertionOperator_comp_commute C V p.toAdd q.toAdd)

theorem insertionExpAction_diagonal (g : C.carrier) (p : C.Fraction) :
    insertionExpAction C V (Multiplicative.ofAdd ((C.fractionUnits g : C.Fraction) * p)) *
        insertionDiagonalAction C V g =
      insertionDiagonalAction C V g * insertionExpAction C V (Multiplicative.ofAdd p) := by
  apply LinearMap.ext
  intro x
  funext n
  let D := insertionDiagonalAction C V g
  let A := insertionOperator C V ((C.fractionUnits g : C.Fraction) * p)
  let B := insertionOperator C V p
  change GradedExponential.exp (InsertionGrade C V) A (D x) n =
    insertionDiagonalGradeAction C V n g (GradedExponential.exp (InsertionGrade C V) B x n)
  rw [GradedExponential.exp_apply, GradedExponential.exp_apply,
    map_sum (insertionDiagonalGradeAction C V n g)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(insertionDiagonalGradeAction C V n g).map_smul]
  exact congrArg ((k.factorial : ℚ)⁻¹ • ·)
    (congrArg (fun y : InsertionModule C V => y n)
      (DFunLike.congr_fun (Module.End.commute_pow_left_of_commute (insertionOperator_diagonal C V g p) k) x))

/-- The semidirect-product action `([p], g) ↦ exp(λ_p) ∘ g`. -/
def insertionSuccessorAction : C.successor.carrier →* (Module.End ℚ (InsertionModule C V))ˣ :=
  SemidirectProduct.lift (insertionExpAction C V).toHomUnits (insertionDiagonalAction C V).toHomUnits
    (by
      intro g
      apply MonoidHom.ext
      intro p
      apply Units.ext
      change insertionExpAction C V (Multiplicative.ofAdd ((C.fractionUnits g : C.Fraction) * p.toAdd)) =
        insertionDiagonalAction C V g * insertionExpAction C V (Multiplicative.ofAdd p.toAdd) *
          insertionDiagonalAction C V g⁻¹
      rw [← insertionExpAction_diagonal C V g p.toAdd, mul_assoc, ← map_mul, mul_inv_cancel,
        map_one, mul_one])

theorem insertionExpAction_sub_mem_filtration (p : C.Fraction) {r : ℕ} {x : InsertionModule C V}
    (hx : x ∈ insertionFiltration C V r) :
    insertionExpAction C V (Multiplicative.ofAdd p) x - x ∈ insertionFiltration C V (r + 1) :=
  GradedExponential.exp_sub_mem_filtration (InsertionGrade C V) (insertionOperator_raises C V p) hx

theorem insertionDiagonalAction_mem_filtration (g : C.carrier) {r : ℕ} {x : InsertionModule C V}
    (hx : x ∈ insertionFiltration C V r) :
    insertionDiagonalAction C V g x ∈ insertionFiltration C V r := by
  intro n hn
  rw [insertionDiagonalAction_apply, hx n hn, map_zero]

theorem insertionExpAction_mem_filtration (p : Multiplicative C.Fraction) {r : ℕ}
    {x : InsertionModule C V} (hx : x ∈ insertionFiltration C V r) :
    insertionExpAction C V p x ∈ insertionFiltration C V r := by
  have h := insertionExpAction_sub_mem_filtration C V p.toAdd hx
  have h' : insertionExpAction C V p x - x ∈ insertionFiltration C V r :=
    GradedExponential.filtration_antitone (InsertionGrade C V) (Nat.le_succ r) h
  simpa only [sub_add_cancel] using (insertionFiltration C V r).add_mem h' hx

theorem insertionSuccessorAction_mem_filtration (b : C.successor.carrier) {r : ℕ}
    {x : InsertionModule C V} (hx : x ∈ insertionFiltration C V r) :
    (insertionSuccessorAction C V b : Module.End ℚ (InsertionModule C V)) x ∈
      insertionFiltration C V r :=
  insertionExpAction_mem_filtration C V b.left (insertionDiagonalAction_mem_filtration C V b.right hx)

/-- The lamps act trivially on the associated homogeneous quotient. -/
theorem insertionExpAction_grade_apply (p : C.Fraction) {r : ℕ} {x : InsertionModule C V}
    (hx : x ∈ insertionFiltration C V r) :
    insertionExpAction C V (Multiplicative.ofAdd p) x r = x r :=
  GradedExponential.exp_apply_eq_self_of_mem_filtration (InsertionGrade C V)
    (insertionOperator_raises C V p) hx

theorem insertionSuccessorAction_grade_apply (b : C.successor.carrier) {r : ℕ}
    {x : InsertionModule C V} (hx : x ∈ insertionFiltration C V r) :
    (insertionSuccessorAction C V b : Module.End ℚ (InsertionModule C V)) x r =
      insertionDiagonalGradeAction C V r b.right (x r) :=
  insertionExpAction_grade_apply C V b.left.toAdd (insertionDiagonalAction_mem_filtration C V b.right hx)

/-- Linear extension of the successor action to its rational group algebra. -/
def insertionSuccessorRepresentation :
    MonoidAlgebra ℚ C.successor.carrier →ₐ[ℚ] Module.End ℚ (InsertionModule C V) :=
  MonoidAlgebra.lift ℚ _ C.successor.carrier
    { toFun := fun b => insertionSuccessorAction C V b
      map_one' := congrArg Units.val (map_one (insertionSuccessorAction C V))
      map_mul' a b := congrArg Units.val (map_mul (insertionSuccessorAction C V) a b) }

theorem insertionSuccessorRepresentation_mem_filtration (a : MonoidAlgebra ℚ C.successor.carrier)
    {r : ℕ} {x : InsertionModule C V} (hx : x ∈ insertionFiltration C V r) :
    insertionSuccessorRepresentation C V a x ∈ insertionFiltration C V r := by
  induction a using MonoidAlgebra.induction_on with
  | hM b =>
    change (MonoidAlgebra.lift ℚ (Module.End ℚ (InsertionModule C V)) C.successor.carrier _)
      (MonoidAlgebra.of ℚ C.successor.carrier b) x ∈ insertionFiltration C V r
    rw [MonoidAlgebra.lift_of]
    exact insertionSuccessorAction_mem_filtration C V b hx
  | hadd a b ha hb =>
    rw [map_add (insertionSuccessorRepresentation C V), LinearMap.add_apply]
    exact (insertionFiltration C V r).add_mem ha hb
  | hsmul q a ha =>
    rw [map_smul (insertionSuccessorRepresentation C V), LinearMap.smul_apply]
    exact (insertionFiltration C V r).smul_mem q ha

/-- The module structure over the rational group algebra of the successor group. -/
@[implicit_reducible]
def insertionSuccessorModule : Module (MonoidAlgebra ℚ C.successor.carrier) (InsertionModule C V) :=
  Module.compHom _ (insertionSuccessorRepresentation C V).toRingHom

local instance insertionSuccessorModuleInst :
    Module (MonoidAlgebra ℚ C.successor.carrier) (InsertionModule C V) := insertionSuccessorModule C V

/-- The degree filtration consists of submodules for the full group-algebra action. -/
def insertionSuccessorFiltration (r : ℕ) : Submodule (MonoidAlgebra ℚ C.successor.carrier)
    (InsertionModule C V) where
  carrier := insertionFiltration C V r
  zero_mem' := (insertionFiltration C V r).zero_mem
  add_mem' := (insertionFiltration C V r).add_mem
  smul_mem' a _ hx := insertionSuccessorRepresentation_mem_filtration C V a hx

end
end HZFormalization