import HZFormalization.SplitProjectiveExhaustion
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Projectivity from finite systems of linear equations -/

namespace HZFormalization

open scoped BigOperators

variable {R M : Type u} [Ring R] [Nontrivial R] [AddCommGroup M] [Module R M]

/-- A submodule in which finite linear systems with its right-hand sides can be solved
whenever they can be solved in the ambient module. -/
def FiniteEquationClosed (P : Submodule R M) : Prop :=
  ∀ (A B : Type u) [Fintype B] (c : A → B → R) (a : A → P) (x : B → M),
    (∀ i, ∑ j, c i j • x j = (a i : M)) → ∃ y : B → P, ∀ i, ∑ j, c i j • y j = a i

/-- A finite free inclusion splits if its smaller submodule is closed under solving finite systems. -/
theorem finiteEquationClosed_exists_retraction {P Q : Submodule R M} (hPQ : P ≤ Q)
    (hP : FiniteEquationClosed P) [Module.Free R P] [Module.Free R Q] [Module.Finite R Q] :
    ∃ r : Q →ₗ[R] P, r.comp (Submodule.inclusion hPQ) = LinearMap.id := by
  classical
  let bP := Module.Free.chooseBasis R P
  let bQ := Module.Free.chooseBasis R Q
  letI : Finite (Module.Free.ChooseBasisIndex R Q) := Module.Finite.finite_basis bQ
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex R Q)
  let ιP := Module.Free.ChooseBasisIndex R P
  let ιQ := Module.Free.ChooseBasisIndex R Q
  let e := Submodule.inclusion hPQ
  let c (i : ιP) (j : ιQ) := bQ.repr (e (bP i)) j
  have hsol (i : ιP) : ∑ j, c i j • (bQ j : M) = (bP i : M) := by
    simpa only [map_sum, map_smul] using congrArg Q.subtype (bQ.sum_repr (e (bP i)))
  obtain ⟨y, hy⟩ := hP ιP ιQ c bP (fun j => (bQ j : M)) hsol
  refine ⟨bQ.constr ℕ y, ?_⟩
  apply bP.ext
  intro i
  change bQ.constr ℕ y (e (bP i)) = bP i
  rw [Module.Basis.constr_apply_fintype]
  exact hy i

/-- A countable module is projective if every finite set is contained in a finitely generated free
submodule closed under solving finite linear systems. -/
theorem projective_of_countable_finiteEquationClosed [Countable M]
    (hlocal : ∀ T : Finset M, ∃ P : Submodule R M, (∀ x ∈ T, x ∈ P) ∧
      Module.Free R P ∧ Module.Finite R P ∧ FiniteEquationClosed P) :
    Module.Projective R M := by
  classical
  let Good := {P : Submodule R M // Module.Free R P ∧ Module.Finite R P ∧ FiniteEquationClosed P}
  have hexists (P : Good) (x : M) : ∃ Q : Good, P.val ≤ Q.val ∧ x ∈ Q.val := by
    obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp P.property.2.1
    obtain ⟨Q, hQ, hfree, hfinite, hclosed⟩ := hlocal (insert x s)
    have hle : Submodule.span R (↑s : Set M) ≤ Q :=
      Submodule.span_le.mpr fun z hz => hQ z (Finset.mem_insert_of_mem hz)
    exact ⟨⟨Q, hfree, hfinite, hclosed⟩, hs ▸ hle, hQ x (Finset.mem_insert_self _ _)⟩
  let next (P : Good) (x : M) : Good := Classical.choose (hexists P x)
  have hnext (P : Good) (x : M) : P.val ≤ (next P x).val ∧ x ∈ (next P x).val :=
    Classical.choose_spec (hexists P x)
  obtain ⟨P, _, hfree, hfinite, hclosed⟩ := hlocal ∅
  obtain ⟨f, hf⟩ := exists_surjective_nat M
  let seq : ℕ → Good := Nat.rec ⟨P, hfree, hfinite, hclosed⟩ (fun n p => next p (f n))
  let Z (n : ℕ) := (seq n).val
  have hle (n : ℕ) : Z n ≤ Z (n + 1) := (hnext (seq n) (f n)).1
  have hmono : Monotone Z := monotone_nat_of_le_succ hle
  have hcover (x : M) : ∃ n, x ∈ Z n := by
    obtain ⟨n, rfl⟩ := hf x
    exact ⟨n + 1, (hnext (seq n) (f n)).2⟩
  have hsplit (n : ℕ) : ∃ r : Z (n + 1) →ₗ[R] Z n,
      r.comp (Submodule.inclusion (hmono (Nat.le_succ n))) = LinearMap.id := by
    letI : Module.Free R (Z n) := (seq n).property.1
    letI : Module.Free R (Z (n + 1)) := (seq (n + 1)).property.1
    letI : Module.Finite R (Z (n + 1)) := (seq (n + 1)).property.2.1
    exact finiteEquationClosed_exists_retraction (hmono (Nat.le_succ n)) (seq n).property.2.2
  choose r hr using hsplit
  letI : ∀ n, Module.Projective R (Z n) := fun n => by
    letI : Module.Free R (Z n) := (seq n).property.1
    infer_instance
  exact projective_of_split_exhaustion Z hmono hcover r hr

omit [Nontrivial R] in
/-- Any finite set of a free module lies in a finite free direct summand. -/
theorem exists_finite_free_retract_containing [Module.Free R M] (T : Finset M) :
    ∃ P : Submodule R M, (∀ x ∈ T, x ∈ P) ∧ Module.Free R P ∧ Module.Finite R P ∧
      ∃ r : M →ₗ[R] P, r.comp P.subtype = LinearMap.id := by
  classical
  let e := (Module.Free.chooseBasis R M).repr
  let A := Module.Free.ChooseBasisIndex R M
  let U : Finset A := T.biUnion fun x => (e x).support
  let f : (↑U : Type u) → A := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  let J := Finsupp.lmapDomain R R f
  let Q := Finsupp.lcomapDomain (R := R) (M := R) f hf
  let j := e.symm.toLinearMap.comp J
  have hj : Function.Injective j := e.symm.injective.comp (Finsupp.mapDomain_injective hf)
  let b := LinearEquiv.ofInjective j hj
  let r := b.toLinearMap.comp (Q.comp e.toLinearMap)
  refine ⟨j.range, ?_, Module.Free.of_equiv b, Module.Finite.equiv b, ⟨r, ?_⟩⟩
  · intro x hx
    refine ⟨Q (e x), ?_⟩
    change e.symm (J (Q (e x))) = x
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Finsupp.mapDomain_comapDomain f hf _ (fun a ha =>
      ⟨⟨a, Finset.mem_biUnion.mpr ⟨x, hx, ha⟩⟩, rfl⟩)
  · apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := b.surjective x
    change b (Q (e (e.symm (J z)))) = b z
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg b (Finsupp.leftInverse_lcomapDomain_mapDomain f hf z)

end HZFormalization