import HZFormalization.BalancedPresentation
import HZFormalization.BalancedCentral
import HZFormalization.EquationRenaming
import HZFormalization.EquationSubstitution

/-! # Flattening a second system over a balanced presentation -/

universe u v w

namespace HZFormalization.BalancedPresentation

variable {G I : Type u} {J : Type v} {K : Type w} [Group G] [Group K] (S : BalancedSystem G I)

/-- Every element of a balanced presentation can be represented by a balanced word.
Use the defining right-hand side in place of each new generator. -/
theorem exists_balanced_word (z : Adjoined S) :
    ∃ w : EquationWord G I, (∀ i, w.exponent i = 0) ∧
      (w.mapCoefficients (unit S)).eval (variableValue S) = z := by
  obtain ⟨z, rfl⟩ := presentation_surjective S z
  induction z using FreeGroup.induction_on with
  | C1 => exact ⟨[], fun _ => rfl, (map_one _).symm⟩
  | of a =>
    cases a with
    | inl g =>
      exact ⟨[.coefficient g], fun _ => rfl, mul_one (unit S g)⟩
    | inr i =>
      exact ⟨S.rhs i, S.balanced i, (variableValue_isSolution S i).symm⟩
  | inv_of a ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨w.inverse, fun i => by simp [hw i], ?_⟩
    rw [EquationWord.mapCoefficients_inverse, EquationWord.eval_inverse, he, map_inv]
  | mul a b ha hb =>
    obtain ⟨w, hw, he⟩ := ha
    obtain ⟨w', hw', he'⟩ := hb
    refine ⟨w ++ w', fun i => by simp [hw i, hw' i], ?_⟩
    rw [EquationWord.mapCoefficients_append, EquationWord.eval_append, he, he', map_mul]

private noncomputable def coefficientWord (z : Adjoined S) : EquationWord G I :=
  (exists_balanced_word S z).choose

private theorem coefficientWord_balanced (z : Adjoined S) :
    ∀ i, (coefficientWord S z).exponent i = 0 :=
  (exists_balanced_word S z).choose_spec.1

private theorem coefficientWord_eval (p : Adjoined S →* K) (z : Adjoined S) :
    ((coefficientWord S z).mapCoefficients (p.comp (unit S))).eval (p ∘ variableValue S) = p z := by
  change ((coefficientWord S z).mapCoefficients ((p : Adjoined S → K) ∘ (unit S : G → Adjoined S))).eval
    (p ∘ variableValue S) = p z
  rw [← EquationWord.mapCoefficients_comp (g := p) (f := unit S), EquationWord.eval_mapCoefficients]
  exact congrArg p (exists_balanced_word S z).choose_spec.2

/-- Regard two successive systems as one system over the original coefficient group. -/
noncomputable def flatten (T : BalancedSystem (Adjoined S) J) : BalancedSystem G (I ⊕ J) where
  rhs := Sum.elim
    (fun i => (S.rhs i).mapVariables Sum.inl)
    (fun j => EquationWord.substituteCoefficients (fun z => (coefficientWord S z).mapVariables Sum.inl)
      ((T.rhs j).mapVariables Sum.inr))
  balanced := by
    rintro (i | j) k
    · exact EquationWord.balanced_mapVariables Sum.inl Sum.inl_injective (S.rhs i) (S.balanced i) k
    · change (EquationWord.substituteCoefficients _ ((T.rhs j).mapVariables Sum.inr)).exponent k = 0
      rw [EquationWord.exponent_substituteCoefficients _ (fun z =>
        EquationWord.balanced_mapVariables Sum.inl Sum.inl_injective _ (coefficientWord_balanced S z))]
      exact EquationWord.balanced_mapVariables Sum.inr Sum.inr_injective (T.rhs j) (T.balanced j) k

/-- A solution of the flattened system recovers a solution of the second system
over a transfinitely nilpotent image of the first presentation. -/
theorem solution_of_flatten (T : BalancedSystem (Adjoined S) J) (p : Adjoined S →* K)
    (hK : TransfinitelyNilpotent K) {x : I ⊕ J → K}
    (hx : ((flatten S T).mapCoefficients (p.comp (unit S))).IsSolution x) :
    (T.mapCoefficients p).IsSolution (x ∘ Sum.inr) := by
  have hx₁ : (S.mapCoefficients (p.comp (unit S))).IsSolution (x ∘ Sum.inl) := by
    intro i
    have h := hx (Sum.inl i)
    change x (Sum.inl i) = (((S.rhs i).mapVariables Sum.inl).mapCoefficients (p.comp (unit S))).eval x at h
    rwa [← EquationWord.mapVariables_mapCoefficients, EquationWord.eval_mapVariables] at h
  have hp := (variableValue_isSolution S).mapCoefficients p
  rw [BalancedSystem.mapCoefficients_comp] at hp
  have hleft : x ∘ Sum.inl = p ∘ variableValue S :=
    BalancedSystem.solution_eq_of_transfinitelyNilpotent hx₁ hp hK
  intro j
  have h := hx (Sum.inr j)
  change x (Sum.inr j) =
    ((EquationWord.substituteCoefficients (fun z => (coefficientWord S z).mapVariables Sum.inl)
      ((T.rhs j).mapVariables Sum.inr)).mapCoefficients (p.comp (unit S))).eval x at h
  rw [EquationWord.eval_substituteCoefficients] at h
  have hcoef : (fun z => (((coefficientWord S z).mapVariables Sum.inl).mapCoefficients
      (p.comp (unit S))).eval x) = (p : Adjoined S → K) := by
    funext z
    rw [← EquationWord.mapVariables_mapCoefficients, EquationWord.eval_mapVariables, hleft, coefficientWord_eval]
  rwa [hcoef, ← EquationWord.mapVariables_mapCoefficients, EquationWord.eval_mapVariables] at h

end HZFormalization.BalancedPresentation
