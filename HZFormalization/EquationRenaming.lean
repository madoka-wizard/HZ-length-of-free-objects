import HZFormalization.BalancedEquations

/-! # Renaming the variables in group equation words -/

namespace HZFormalization

namespace EquationLetter

variable {G I J : Type*}

/-- Replace the variable names without changing the coefficients or signs. -/
def mapVariables (e : I → J) : EquationLetter G I → EquationLetter G J
  | .coefficient a => .coefficient a
  | .positive i => .positive (e i)
  | .negative i => .negative (e i)

end EquationLetter

namespace EquationWord

variable {G H I J K : Type*}

/-- Rename all variable occurrences in a word. -/
def mapVariables (e : I → J) (w : EquationWord G I) : EquationWord G J :=
  w.map (EquationLetter.mapVariables e)

@[simp] theorem mapVariables_id (w : EquationWord G I) : w.mapVariables id = w := by
  unfold mapVariables
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro l _
  cases l <;> rfl

theorem mapVariables_comp (e : I → J) (d : J → K) (w : EquationWord G I) :
    (w.mapVariables e).mapVariables d = w.mapVariables (d ∘ e) := by
  simp only [mapVariables, List.map_map]
  apply List.map_congr_left
  intro l _
  cases l <;> rfl

theorem mapVariables_mapCoefficients (e : I → J) (f : G → H) (w : EquationWord G I) :
    (w.mapCoefficients f).mapVariables e = (w.mapVariables e).mapCoefficients f := by
  simp only [mapVariables, mapCoefficients, List.map_map]
  apply List.map_congr_left
  intro l _
  cases l <;> rfl

@[simp] theorem eval_mapVariables [Group G] (e : I → J) (x : J → G) (w : EquationWord G I) :
    (w.mapVariables e).eval x = w.eval (x ∘ e) := by
  simp only [mapVariables, eval, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro l _
  cases l <;> rfl

theorem exponent_mapVariables (e : I → J) (he : Function.Injective e) (w : EquationWord G I) (i : I) :
    (w.mapVariables e).exponent (e i) = w.exponent i := by
  classical
  simp only [mapVariables, exponent, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  cases l <;> simp [EquationLetter.mapVariables, EquationLetter.exponent, he.eq_iff]

theorem exponent_mapVariables_of_notMem_range (e : I → J) (w : EquationWord G I) {j : J}
    (hj : j ∉ Set.range e) : (w.mapVariables e).exponent j = 0 := by
  classical
  induction w with
  | nil => rfl
  | cons l w ih =>
    change (EquationLetter.mapVariables e l).exponent j + exponent j (mapVariables e w) = 0
    rw [ih, add_zero]
    have hne (i : I) : e i ≠ j := fun h => hj ⟨i, h⟩
    cases l <;> simp [EquationLetter.mapVariables, EquationLetter.exponent, hne]

/-- An injective renaming preserves balance in every output variable. -/
theorem balanced_mapVariables (e : I → J) (he : Function.Injective e) (w : EquationWord G I)
    (hw : ∀ i, w.exponent i = 0) (j : J) : (w.mapVariables e).exponent j = 0 := by
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact (exponent_mapVariables e he w i).trans (hw i)
  · exact exponent_mapVariables_of_notMem_range e w hj

end EquationWord

end HZFormalization
