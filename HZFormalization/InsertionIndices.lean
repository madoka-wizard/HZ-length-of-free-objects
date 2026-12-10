import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-! # Insertion index maps -/

namespace HZFormalization

/-- The distinguished coordinate is `none`, and the remaining coordinates are indexed by `Fin n`. -/
abbrev InsertionIndices (n : ℕ) := Option (Fin n)

/-- The injection omitting a specified non-distinguished coordinate. -/
def insertionOmit {n : ℕ} (i : Fin (n + 1)) : InsertionIndices n ↪ InsertionIndices (n + 1) where
  toFun := Option.map i.succAbove
  inj' := by
    rintro (_ | a) (_ | b) h
    · rfl
    · cases h
    · cases h
    · exact congrArg some (Fin.succAbove_right_injective (Option.some.inj h))

theorem insertionOmit_missing {n : ℕ} (i : Fin (n + 1)) :
    some i ∉ Set.range (insertionOmit i) := by
  rintro ⟨_ | j, h⟩
  · cases h
  · exact Fin.succAbove_ne i j (Option.some.inj h)

private def omitSubtypeEquiv {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    {j // j ≠ i} ≃ {j // j ≠ e i} :=
  e.subtypeEquiv fun _ => ⟨fun h heq => h (e.injective heq), fun h heq => h (congrArg e heq)⟩

def inducedOmitPerm {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv i).trans <| (omitSubtypeEquiv e i).trans
    (finSuccAboveEquiv (e i)).symm

private theorem inducedOmitPerm_succAbove {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1))
    (j : Fin n) :
    (e i).succAbove (inducedOmitPerm e i j) = e (i.succAbove j) := by
  change (finSuccAboveEquiv (e i) ((finSuccAboveEquiv (e i)).symm
    ((omitSubtypeEquiv e i) (finSuccAboveEquiv i j)))).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem insertionOmit_trans_perm {n : ℕ} (e : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    (insertionOmit i).trans e.optionCongr.toEmbedding =
      (inducedOmitPerm e i).optionCongr.toEmbedding.trans (insertionOmit (e i)) := by
  apply Function.Embedding.ext
  rintro (_ | j)
  · rfl
  · exact congrArg some (inducedOmitPerm_succAbove e i j).symm


/-- Swapping the insertion order of two distinct coordinates. -/
def doubleOmitSwap (n : ℕ) : Fin (n + 2) × Fin (n + 1) ≃ Fin (n + 2) × Fin (n + 1) :=
  Function.Involutive.toPerm (fun ij => (ij.1.succAbove ij.2, ij.2.predAbove ij.1)) (by
    rintro ⟨i, j⟩
    have h := Fin.succAbove_succAbove_predAbove i j
    refine Prod.ext h (Fin.succAbove_right_injective (p := i) ?_)
    simpa only [h] using Fin.succAbove_succAbove_predAbove (i.succAbove j) (j.predAbove i))

/-- The injections omitting two coordinates agree after swapping their omission order. -/
theorem insertionOmit_trans_omit {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (insertionOmit j).trans (insertionOmit i) =
      (insertionOmit (j.predAbove i)).trans (insertionOmit (i.succAbove j)) := by
  apply Function.Embedding.ext
  rintro (_ | k)
  · rfl
  · exact congrArg some (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm

end HZFormalization
