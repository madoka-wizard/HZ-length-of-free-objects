import HZFormalization.BalancedCountable

/-! # Reindexing and restricting balanced systems -/

universe u v w

namespace HZFormalization
namespace BalancedSystem

variable {K : Type u} {J : Type v} {I : Type w}

/-- Transport the indices of a balanced system along an equivalence. -/
noncomputable def reindex (system : BalancedSystem K J) (e : J ≃ I) : BalancedSystem K I where
  rhs i := (system.rhs (e.symm i)).mapVariables e
  balanced i j := EquationWord.balanced_mapVariables e e.injective
    (system.rhs (e.symm i)) (system.balanced (e.symm i)) j

theorem isSolution_reindex_iff [Group K] (system : BalancedSystem K J) (e : J ≃ I) (x : I → K) :
    (system.reindex e).IsSolution x ↔ system.IsSolution (x ∘ e) := by
  constructor
  · intro h j
    simpa only [reindex, Equiv.symm_apply_apply, EquationWord.eval_mapVariables, Function.comp_apply] using h (e j)
  · intro h i
    simpa only [reindex, Equiv.apply_symm_apply, EquationWord.eval_mapVariables, Function.comp_apply] using h (e.symm i)

theorem restrict_rhs_eval_of_agree [Group K] (system : BalancedSystem K J) {A : Set J}
    (hA : system.ForwardClosed A) {x : A → K} {y : J → K}
    (hxy : ∀ i : A, x i = y i.val) (i : A) :
    ((system.restrict hA).rhs i).eval x = (system.rhs i.val).eval y := by
  rw [show x = y ∘ Subtype.val from funext hxy]
  simpa only [BalancedSystem.mapCoefficients_id] using system.restrict_rhs_eval hA (id : K → K) y i

/-- A solution restricts to a closed subsystem. -/
theorem IsSolution.restrict [Group K] {system : BalancedSystem K J} {x : J → K}
    (h : system.IsSolution x) {A : Set J} (hA : system.ForwardClosed A) :
    (system.restrict hA).IsSolution (fun i => x i.val) :=
  fun i => (h i.val).trans (system.restrict_rhs_eval_of_agree hA (fun _ => rfl) i).symm

end BalancedSystem
end HZFormalization
