import HZFormalization.BalancedEquations

/-! # Substitution of finite words for coefficients -/

namespace HZFormalization.EquationWord

variable {G H K I : Type*}

@[simp] theorem mapCoefficients_append (f : G → H) (w z : EquationWord G I) :
    mapCoefficients f (w ++ z) = mapCoefficients f w ++ mapCoefficients f z :=
  List.map_append

@[simp] theorem mapCoefficients_inverse [Group G] [Group H] (f : G →* H) (w : EquationWord G I) :
    w.inverse.mapCoefficients f = (w.mapCoefficients f).inverse := by
  simp only [mapCoefficients, inverse, ← List.map_reverse, List.map_map]
  apply congrArg (fun k : EquationLetter G I → EquationLetter H I => w.reverse.map k)
  funext l
  cases l <;> simp [EquationLetter.inverse, EquationLetter.mapCoefficients]

/-- Replace each coefficient by a word, retaining each signed variable. -/
def substituteCoefficients (f : G → EquationWord H I) : EquationWord G I → EquationWord H I
  | [] => []
  | .coefficient g :: w => f g ++ substituteCoefficients f w
  | .positive i :: w => .positive i :: substituteCoefficients f w
  | .negative i :: w => .negative i :: substituteCoefficients f w

/-- Substitution by balanced words leaves all variable exponent sums unchanged. -/
theorem exponent_substituteCoefficients (f : G → EquationWord H I)
    (hf : ∀ g i, (f g).exponent i = 0) (w : EquationWord G I) (i : I) :
    (substituteCoefficients f w).exponent i = w.exponent i := by
  induction w with
  | nil => rfl
  | cons letter w ih =>
    cases letter with
    | coefficient g =>
      rw [substituteCoefficients, exponent_append, hf, zero_add, ih]
      change EquationWord.exponent i w = 0 + EquationWord.exponent i w
      rw [zero_add]
    | positive j =>
      change (EquationLetter.positive (K := H) j).exponent i +
        (substituteCoefficients f w).exponent i =
          (EquationLetter.positive (K := G) j).exponent i + EquationWord.exponent i w
      rw [ih]
      rfl
    | negative j =>
      change (EquationLetter.negative (K := H) j).exponent i +
        (substituteCoefficients f w).exponent i =
          (EquationLetter.negative (K := G) j).exponent i + EquationWord.exponent i w
      rw [ih]
      rfl

/-- Evaluating a substituted word is evaluation with the values of the substituted coefficients. -/
theorem eval_substituteCoefficients [Group K] (f : G → EquationWord H I) (k : H → K)
    (x : I → K) (w : EquationWord G I) :
    ((substituteCoefficients f w).mapCoefficients k).eval x =
      (w.mapCoefficients (fun g => ((f g).mapCoefficients k).eval x)).eval x := by
  induction w with
  | nil => rfl
  | cons letter w ih =>
    cases letter with
    | coefficient g =>
      rw [substituteCoefficients, mapCoefficients_append, eval_append, ih]
      rfl
    | positive i =>
      change x i * ((substituteCoefficients f w).mapCoefficients k).eval x =
        x i * (mapCoefficients _ w).eval x
      rw [ih]
    | negative i =>
      change (x i)⁻¹ * ((substituteCoefficients f w).mapCoefficients k).eval x =
        (x i)⁻¹ * (mapCoefficients _ w).eval x
      rw [ih]

end HZFormalization.EquationWord
