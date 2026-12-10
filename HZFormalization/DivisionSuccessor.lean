import HZFormalization.SurfaceExponential
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Countable.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-! # Biordered semidirect products and the division-ring successor -/

namespace HZFormalization

section Semidirect

variable {A B : Type*} [Group A] [Group B] (action : B →* MulAut A)

theorem countable_semidirectProduct [Countable A] [Countable B] :
    Countable (A ⋊[action] B) :=
  (SemidirectProduct.equivProd (φ := action)).injective.countable

theorem isSolvable_semidirectProduct [IsSolvable A] [IsSolvable B] :
    IsSolvable (A ⋊[action] B) :=
  solvable_of_ker_le_range (SemidirectProduct.inl (φ := action)) SemidirectProduct.rightHom
    (SemidirectProduct.range_inl_eq_ker_rightHom (φ := action)).ge

variable [LinearOrder A] [LinearOrder B]

/-- The lexicographic order comparing the quotient coordinate first. -/
@[implicit_reducible]
def semidirectLexOrder : LinearOrder (A ⋊[action] B) :=
  LinearOrder.lift' (fun x => toLex (x.right, x.left)) (by
    intro x y h
    have hp := toLex.injective h
    exact SemidirectProduct.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))

local instance : LinearOrder (A ⋊[action] B) := semidirectLexOrder action

theorem semidirectLex_lt_iff (x y : A ⋊[action] B) :
    x < y ↔ x.right < y.right ∨ x.right = y.right ∧ x.left < y.left :=
  Prod.Lex.toLex_lt_toLex

theorem semidirectLex_mulLeftStrictMono [MulLeftStrictMono A] [MulLeftStrictMono B]
    (hAction : ∀ b, StrictMono (action b)) : MulLeftStrictMono (A ⋊[action] B) := by
  refine ⟨?_⟩
  intro z x y hxy
  apply (semidirectLex_lt_iff action _ _).mpr
  rcases (semidirectLex_lt_iff action _ _).mp hxy with h | ⟨hr, hl⟩
  · exact Or.inl (mul_lt_mul_right h z.right)
  · exact Or.inr ⟨congrArg (z.right * ·) hr, mul_lt_mul_right (hAction z.right hl) z.left⟩

theorem semidirectLex_mulRightStrictMono [MulRightStrictMono A] [MulRightStrictMono B] :
    MulRightStrictMono (A ⋊[action] B) := by
  refine ⟨?_⟩
  intro z x y hxy
  apply (semidirectLex_lt_iff action _ _).mpr
  rcases (semidirectLex_lt_iff action _ _).mp hxy with h | ⟨hr, hl⟩
  · exact Or.inl (mul_lt_mul_left h z.right)
  · refine Or.inr ⟨congrArg (· * z.right) hr, ?_⟩
    change x.left * action x.right z.left < y.left * action y.right z.left
    rw [hr]
    exact mul_lt_mul_left hl _

theorem semidirectLex_isMulTorsionFree
    [MulLeftStrictMono A] [MulLeftStrictMono B] [MulRightStrictMono A] [MulRightStrictMono B]
    (hAction : ∀ b, StrictMono (action b)) : IsMulTorsionFree (A ⋊[action] B) := by
  letI := semidirectLex_mulLeftStrictMono action hAction
  letI := semidirectLex_mulRightStrictMono action
  infer_instance

end Semidirect

section DivisionSuccessor

variable {D B : Type*} [DivisionRing D] [Group B] (units : B →* Dˣ)

/-- The action for the successor group in the rational group-algebra fraction tower. -/
def divisionSuccessorAction : B →* MulAut (Multiplicative D) :=
  (ringUnitAction D).comp units

/-- The additive group of the division ring, extended by the acting group. -/
abbrev DivisionSuccessor := Multiplicative D ⋊[divisionSuccessorAction units] B

theorem divisionSuccessor_countable [Countable D] [Countable B] :
    Countable (DivisionSuccessor units) := by
  letI : Countable (Multiplicative D) := Multiplicative.toAdd.injective.countable
  exact countable_semidirectProduct (divisionSuccessorAction units)

theorem divisionSuccessor_isSolvable [IsSolvable B] :
    IsSolvable (DivisionSuccessor units) :=
  isSolvable_semidirectProduct (divisionSuccessorAction units)

variable [LinearOrder D] [LinearOrder B]

@[implicit_reducible]
def divisionSuccessorOrder : LinearOrder (DivisionSuccessor units) :=
  semidirectLexOrder (divisionSuccessorAction units)

local instance : LinearOrder (DivisionSuccessor units) := divisionSuccessorOrder units

variable [IsStrictOrderedRing D]

omit [LinearOrder B] in
theorem divisionSuccessor_action_strictMono (hPos : ∀ b, 0 < (units b : D)) (b : B) :
    StrictMono (divisionSuccessorAction units b) := by
  intro x y h
  change (units b : D) * x.toAdd < (units b : D) * y.toAdd
  exact mul_lt_mul_of_pos_left h (hPos b)

theorem divisionSuccessor_mulLeftStrictMono [MulLeftStrictMono B]
    (hPos : ∀ b, 0 < (units b : D)) : MulLeftStrictMono (DivisionSuccessor units) :=
  semidirectLex_mulLeftStrictMono _ (divisionSuccessor_action_strictMono units hPos)

theorem divisionSuccessor_mulRightStrictMono [MulRightStrictMono B] :
    MulRightStrictMono (DivisionSuccessor units) :=
  semidirectLex_mulRightStrictMono _

theorem divisionSuccessor_isMulTorsionFree [MulLeftStrictMono B] [MulRightStrictMono B]
    (hPos : ∀ b, 0 < (units b : D)) : IsMulTorsionFree (DivisionSuccessor units) :=
  semidirectLex_isMulTorsionFree _ (divisionSuccessor_action_strictMono units hPos)

end DivisionSuccessor
end HZFormalization
