import HZFormalization.InsertionDegreeZeroInjection

/-! # The normal factor action on the insertion filtration -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule

variable (C : OreTowerStage.{0})

local notation "B" => C.successor.carrier
local notation "α" => divisionSuccessorAction C.fractionUnits

private theorem insertionSuccessorRepresentation_inl (V : Type) [AddCommGroup V] [Module ℚ V]
    (p : Multiplicative C.Fraction) :
    insertionSuccessorRepresentation C V (MonoidAlgebra.of ℚ B (SemidirectProduct.inl (φ := α) p)) =
      insertionExpAction C V p := by
  change (MonoidAlgebra.lift ℚ (Module.End ℚ (InsertionModule C V)) B _)
    (MonoidAlgebra.of ℚ B (SemidirectProduct.inl p)) = _
  rw [MonoidAlgebra.lift_of]
  change (↑((insertionExpAction C V).toHomUnits p *
    (insertionDiagonalAction C V).toHomUnits (1 : C.carrier)) : Module.End ℚ (InsertionModule C V)) = _
  rw [map_one, mul_one]
  rfl

theorem insertionNormalDifference_pow (V : Type) [AddCommGroup V] [Module ℚ V]
    (p : Multiplicative C.Fraction) (n : ℕ) (x : InsertionModule C V) :
    (MonoidAlgebra.of ℚ B (SemidirectProduct.inl (φ := α) p) - 1) ^ n • x =
      ((insertionExpAction C V p - LinearMap.id : Module.End ℚ (InsertionModule C V)) ^ n) x := by
  change insertionSuccessorRepresentation C V ((MonoidAlgebra.of ℚ B (SemidirectProduct.inl p) - 1) ^ n) x = _
  rw [map_pow, map_sub, map_one, insertionSuccessorRepresentation_inl]
  rfl

theorem insertionNormalDifference_lower (V : Type) [AddCommGroup V] [Module ℚ V]
    (p : Multiplicative C.Fraction) (n : ℕ) (x : InsertionModule C V)
    (hx : x ∈ insertionFiltration C V n) :
    (MonoidAlgebra.of ℚ B (SemidirectProduct.inl (φ := α) p) - 1) • x ∈ insertionFiltration C V (n + 1) := by
  have he := insertionNormalDifference_pow C V p 1 x
  simp only [pow_one, LinearMap.sub_apply, LinearMap.id_apply] at he
  rw [he]
  exact insertionExpAction_sub_mem_filtration C V p.toAdd hx

variable (V : Type) [AddCommGroup V] [Module ℚ V]

local notation "F" => insertionSuccessorFiltration C V
local notation "M" => InsertionModule C V

/-- The first filtration subgroup consists of the elements with vanishing degree zero. -/
theorem insertionSuccessorFiltration_mem_one_iff (x : M) : x ∈ F 1 ↔ x 0 = 0 := by
  constructor
  · intro hx
    exact hx 0 Nat.zero_lt_one
  · intro hx i hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst i
    exact hx

/-- Powers of a normal-factor difference shift each filtration subgroup. -/
theorem insertionNormalDifference_pow_mem_filtration (p : Multiplicative C.Fraction)
    (r n : ℕ) (x : M) (hx : x ∈ F r) :
    (MonoidAlgebra.of ℚ B (SemidirectProduct.inl (φ := α) p) - 1) ^ n • x ∈ F (r + n) := by
  induction n with
  | zero => simpa only [pow_zero, one_smul, Nat.add_zero] using hx
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact insertionNormalDifference_lower C V p (r + n) _ ih

/-- Powers of the distinguished normal-factor difference give the injective graded maps from degree zero. -/
theorem insertionNormalDifference_unit_pow_mem_succ_iff (n : ℕ) (x : M) :
    (MonoidAlgebra.of ℚ B (SemidirectProduct.inl (φ := α) (Multiplicative.ofAdd (1 : C.Fraction))) - 1) ^ n • x
      ∈ F (n + 1) ↔ x ∈ F 1 := by
  constructor
  · intro hx
    by_contra hn
    have hx0 : x 0 ≠ 0 := fun h => hn ((insertionSuccessorFiltration_mem_one_iff C V x).mpr h)
    rw [insertionNormalDifference_pow] at hx
    exact insertionExpAction_unit_sub_id_pow_not_mem C V n x hx0 hx
  · intro hx
    simpa only [Nat.add_comm 1 n] using
      insertionNormalDifference_pow_mem_filtration C V (Multiplicative.ofAdd (1 : C.Fraction)) 1 n x hx

end
end HZFormalization
