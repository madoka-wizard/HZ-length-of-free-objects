import HZFormalization.BalancedCentral
import HZFormalization.EquationRenaming
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.List

/-!
# Countable restriction and gluing of balanced systems

The variables reachable from a given equation lie in a countable closed subsystem. Unique
solutions of these subsystems glue, since the subsystem of a reachable variable lies inside the
original one. The argument also works when coefficients are transported along a homomorphism.
-/

universe u v w

namespace HZFormalization

namespace EquationWord

variable {G : Type u} {I : Type v}

/-- The finite list of variable occurrences in the word, disregarding signs. -/
def variableOccurrences : EquationWord G I → List I
  | [] => []
  | .coefficient _ :: w => variableOccurrences w
  | .positive i :: w => i :: variableOccurrences w
  | .negative i :: w => i :: variableOccurrences w

/-- Regard a word that uses only names from `A` as a word in that subtype. -/
def restrictVariables (A : Set I) : (w : EquationWord G I) →
    (∀ i ∈ variableOccurrences w, i ∈ A) → EquationWord G A
  | [], _ => []
  | .coefficient a :: w, hw => .coefficient a :: restrictVariables A w hw
  | .positive i :: w, hw => .positive ⟨i, hw i List.mem_cons_self⟩ ::
      restrictVariables A w (fun j hj => hw j (List.mem_cons_of_mem _ hj))
  | .negative i :: w, hw => .negative ⟨i, hw i List.mem_cons_self⟩ ::
      restrictVariables A w (fun j hj => hw j (List.mem_cons_of_mem _ hj))

@[simp] theorem mapVariables_restrictVariables (A : Set I) (w : EquationWord G I)
    (hw : ∀ i ∈ w.variableOccurrences, i ∈ A) : (w.restrictVariables A hw).mapVariables Subtype.val = w := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> exact congrArg (List.cons _) (ih _)

end EquationWord

namespace BalancedSystem

variable {G : Type u} {I : Type v} {K : Type w} [Group K]

/-- The right-hand side of every equation indexed by `A` uses only indices from `A`. -/
def ForwardClosed (S : BalancedSystem G I) (A : Set I) : Prop :=
  ∀ i ∈ A, ∀ j ∈ (S.rhs i).variableOccurrences, j ∈ A

/-- Restrict the equations and variable names to a forward-closed subset. -/
def restrict (S : BalancedSystem G I) {A : Set I} (hA : S.ForwardClosed A) : BalancedSystem G A where
  rhs a := (S.rhs a.val).restrictVariables A (hA a.val a.property)
  balanced a b := by
    have h := EquationWord.exponent_mapVariables (Subtype.val : A → I) Subtype.val_injective
      ((S.rhs a.val).restrictVariables A (hA a.val a.property)) b
    rw [EquationWord.mapVariables_restrictVariables] at h
    exact h.symm.trans (S.balanced a.val b.val)

theorem restrict_rhs_eval (S : BalancedSystem G I) {A : Set I} (hA : S.ForwardClosed A)
    (f : G → K) (x : I → K) (a : A) :
    (((S.restrict hA).mapCoefficients f).rhs a).eval (x ∘ Subtype.val) =
      ((S.mapCoefficients f).rhs a.val).eval x := by
  change (((S.rhs a.val).restrictVariables A (hA a.val a.property)).mapCoefficients f).eval
    (x ∘ Subtype.val) = ((S.rhs a.val).mapCoefficients f).eval x
  rw [← EquationWord.eval_mapVariables, EquationWord.mapVariables_mapCoefficients,
    EquationWord.mapVariables_restrictVariables]

/-- A solution on a forward-closed subset restricts to any smaller forward-closed subset. -/
theorem restrict_solution (S : BalancedSystem G I) {A B : Set I}
    (hA : S.ForwardClosed A) (hB : S.ForwardClosed B) (hAB : A ⊆ B) (f : G → K)
    {x : B → K} (hx : ((S.restrict hB).mapCoefficients f).IsSolution x) :
    ((S.restrict hA).mapCoefficients f).IsSolution (fun a => x ⟨a.val, hAB a.property⟩) := by
  classical
  let y (i : I) : K := if h : i ∈ B then x ⟨i, h⟩ else 1
  have hBfun : y ∘ (Subtype.val : B → I) = x := by
    funext b
    exact dif_pos b.property
  have hAfun : y ∘ (Subtype.val : A → I) = fun a => x ⟨a.val, hAB a.property⟩ := by
    funext a
    exact dif_pos (hAB a.property)
  rw [← hAfun]
  intro a
  rw [restrict_rhs_eval]
  have hb := hx (⟨a.val, hAB a.property⟩ : B)
  rw [← hBfun, restrict_rhs_eval] at hb
  exact hb

private def nextVariable (S : BalancedSystem G I) (i : I) (n : ℕ) : I :=
  (S.rhs i).variableOccurrences.getD n i

private def followVariables (S : BalancedSystem G I) (i : I) (path : List ℕ) : I :=
  path.foldl (nextVariable S) i

private theorem followVariables_append_single (S : BalancedSystem G I) (i : I) (path : List ℕ) (n : ℕ) :
    followVariables S i (path ++ [n]) = nextVariable S (followVariables S i path) n := by
  simp [followVariables, List.foldl_append]

/-- The variable indices reachable from one variable by following right-hand-side occurrences. -/
def forwardClosure (S : BalancedSystem G I) (i : I) : Set I := Set.range (followVariables S i)

theorem mem_forwardClosure (S : BalancedSystem G I) (i : I) : i ∈ S.forwardClosure i := ⟨[], rfl⟩

theorem forwardClosure_countable (S : BalancedSystem G I) (i : I) : (S.forwardClosure i).Countable :=
  Set.countable_range _

theorem forwardClosure_closed (S : BalancedSystem G I) (i : I) : S.ForwardClosed (S.forwardClosure i) := by
  intro k hk j hj
  obtain ⟨path, rfl⟩ := hk
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp hj
  refine ⟨path ++ [n.val], ?_⟩
  rw [followVariables_append_single, nextVariable, List.getD_eq_get, hn]

/-- A forward-closed subset containing the initial index contains its forward closure. -/
theorem forwardClosure_subset (S : BalancedSystem G I) {A : Set I} (hA : S.ForwardClosed A)
    {i : I} (hi : i ∈ A) : S.forwardClosure i ⊆ A := by
  have hnext (k : I) (hk : k ∈ A) (n : ℕ) : nextVariable S k n ∈ A := by
    unfold nextVariable
    by_cases hn : n < (S.rhs k).variableOccurrences.length
    · rw [List.getD_eq_getElem _ _ hn]
      exact hA k hk _ (List.getElem_mem hn)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hn)]
      exact hk
  have hpath (path : List ℕ) (k : I) (hk : k ∈ A) : followVariables S k path ∈ A := by
    induction path generalizing k with
    | nil => exact hk
    | cons n path ih => exact ih (nextVariable S k n) (hnext k hk n)
  rintro _ ⟨path, rfl⟩
  exact hpath path i hi

/-- Existence for natural-number-indexed systems gives existence on every countable index type,
with the same transport of coefficients. -/
theorem exists_solution_of_nat_of_countable [Countable I] (f : G → K)
    (hNat : ∀ T : BalancedSystem G ℕ, ∃ y : ℕ → K, (T.mapCoefficients f).IsSolution y)
    (S : BalancedSystem G I) : ∃ x : I → K, (S.mapCoefficients f).IsSolution x := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat I
  let T : BalancedSystem G ℕ :=
    { rhs := fun n => if h : n ∈ Set.range e then (S.rhs h.choose).mapVariables e else []
      balanced := by
        intro n k
        split_ifs with h
        · exact EquationWord.balanced_mapVariables e he (S.rhs h.choose) (S.balanced h.choose) k
        · rfl }
  have hT (i : I) : T.rhs (e i) = (S.rhs i).mapVariables e := by
    have h : e i ∈ Set.range e := ⟨i, rfl⟩
    dsimp [T]
    rw [dif_pos h]
    exact congrArg (fun j => (S.rhs j).mapVariables e) (he h.choose_spec)
  obtain ⟨y, hy⟩ := hNat T
  refine ⟨y ∘ e, ?_⟩
  intro i
  have h := hy (e i)
  change y (e i) = ((T.rhs (e i)).mapCoefficients f).eval y at h
  rw [hT, ← EquationWord.mapVariables_mapCoefficients, EquationWord.eval_mapVariables] at h
  exact h

/-- Existence of solutions to natural-number-indexed systems over a transfinitely nilpotent target
implies existence and uniqueness for arbitrary index types after transporting the coefficients. -/
theorem existsUnique_solution_of_nat (f : G → K) (hK : TransfinitelyNilpotent K)
    (hNat : ∀ T : BalancedSystem G ℕ, ∃ y : ℕ → K, (T.mapCoefficients f).IsSolution y)
    (S : BalancedSystem G I) : ∃! x : I → K, (S.mapCoefficients f).IsSolution x := by
  have hlocal (i : I) : ∃ x : S.forwardClosure i → K,
      ((S.restrict (S.forwardClosure_closed i)).mapCoefficients f).IsSolution x := by
    letI : Countable (S.forwardClosure i) := (S.forwardClosure_countable i).to_subtype
    exact exists_solution_of_nat_of_countable f hNat _
  choose localSolution hlocal using hlocal
  let x (i : I) := localSolution i ⟨i, S.mem_forwardClosure i⟩
  have hagree (i : I) : x ∘ (Subtype.val : S.forwardClosure i → I) = localSolution i := by
    funext j
    have hsub : S.forwardClosure j.val ⊆ S.forwardClosure i :=
      S.forwardClosure_subset (S.forwardClosure_closed i) j.property
    have hres := S.restrict_solution (S.forwardClosure_closed j.val) (S.forwardClosure_closed i)
      hsub f (hlocal i)
    have heq := solution_eq_of_transfinitelyNilpotent hres (hlocal j.val) hK
    exact (congrFun heq (⟨j.val, S.mem_forwardClosure j.val⟩ : S.forwardClosure j.val)).symm
  have hx : (S.mapCoefficients f).IsSolution x := by
    intro i
    have hi := hlocal i (⟨i, S.mem_forwardClosure i⟩ : S.forwardClosure i)
    rw [← hagree i, restrict_rhs_eval] at hi
    exact hi
  exact ⟨x, hx, fun y hy => solution_eq_of_transfinitelyNilpotent hy hx hK⟩

end BalancedSystem

end HZFormalization
