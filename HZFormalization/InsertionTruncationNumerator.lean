import HZFormalization.InsertionFiltrationComplete
import HZFormalization.InsertionBaseFiltration
import HZFormalization.InsertionPartialFiltration

/-! # Numerator submodules in successive insertion truncations -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule

variable (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V]

local notation "T" => MonoidAlgebra ℚ C.successor.carrier
local notation "F" => insertionSuccessorFiltration C V
local notation "M" => InsertionModule C V

/-- The numerator in the truncation ending at degree `n`. -/
def insertionTruncationNumerator : (n : ℕ) → Submodule T (M ⧸ F (n + 1))
  | 0 => insertionSuccessorBaseTruncation C V
  | n + 1 => insertionSuccessorPartialTruncation C V (n + 1) (Nat.succ_pos n)

private theorem insertionTruncationNumerator_sup_factorKer_of_grade (n : ℕ)
    (P : Submodule ℚ (InsertionGrade C V n)) (L : Submodule T M)
    (hL : ∀ x : M, x ∈ L ↔ x n ∈ P) :
    L.map (F (n + 1)).mkQ ⊔
      (Submodule.factor (insertionSuccessorFiltration_antitone C V (Nat.le_succ n))).ker = ⊤ := by
  classical
  apply top_unique
  intro q _
  obtain ⟨x, hx⟩ := (F (n + 1)).mkQ_surjective q
  let y : M := fun i => if i = n then 0 else x i
  let z : M := fun i => if i = n then x i else 0
  have hy : y ∈ L := (hL y).mpr (by simpa only [y, if_pos rfl] using P.zero_mem)
  have hz : z ∈ F n := fun i hi => if_neg hi.ne
  have hsum : y + z = x := by
    funext i
    change (if i = n then 0 else x i) + (if i = n then x i else 0) = x i
    split_ifs <;> simp only [zero_add, add_zero]
  apply Submodule.mem_sup.mpr
  refine ⟨(F (n + 1)).mkQ y, ⟨y, hy, rfl⟩, (F (n + 1)).mkQ z, ?_, ?_⟩
  · change Submodule.factor _ ((F (n + 1)).mkQ z) = 0
    rw [Submodule.factor_mk]
    exact (Submodule.Quotient.mk_eq_zero (F n)).mpr hz
  · rw [← map_add, hsum, hx]

/-- The numerator and the transition kernel span the entire truncation. -/
theorem insertionTruncationNumerator_sup_factorKer (n : ℕ) :
    insertionTruncationNumerator C V n ⊔
      (Submodule.factor (insertionSuccessorFiltration_antitone C V (Nat.le_succ n))).ker = ⊤ := by
  cases n with
  | zero =>
    exact insertionTruncationNumerator_sup_factorKer_of_grade C V 0
      (insertionBaseGrade C V) (insertionSuccessorBaseProduct C V) (fun _ => Iff.rfl)
  | succ n =>
    exact insertionTruncationNumerator_sup_factorKer_of_grade C V (n + 1)
      (insertionPartialGrade C V (n + 1)) (insertionSuccessorPartialProduct C V (n + 1) (Nat.succ_pos n))
      (fun _ => Iff.rfl)

variable {U : Type} [AddCommGroup U] [Module (MonoidAlgebra ℚ C.successor.carrier) U]

/-- A coefficient map with the bounds of Lemma 6.13 lands in the numerator after truncation. -/
theorem insertionTruncationNumerator_range_le (j : U →ₗ[T] M)
    (hzero : j.range ≤ insertionSuccessorBaseProduct C V)
    (hpos : ∀ n (hn : 0 < n), j.range ≤ insertionSuccessorPartialProduct C V n hn) (n : ℕ) :
    ((F (n + 1)).mkQ.comp j).range ≤ insertionTruncationNumerator C V n := by
  rintro _ ⟨x, rfl⟩
  cases n with
  | zero => exact ⟨j x, hzero (LinearMap.mem_range_self j x), rfl⟩
  | succ n => exact ⟨j x, hpos (n + 1) (Nat.succ_pos n) (LinearMap.mem_range_self j x), rfl⟩

end
end HZFormalization
