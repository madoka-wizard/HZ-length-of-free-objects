import HZFormalization.LowerCentralFinite
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Family

/-! # Iterating the first infinite lower central term

This file gives the subgroup estimates of Lemma 6.18 and the order-theoretic
consequences of detecting nontrivial iterated residuals.
-/

universe u

namespace HZFormalization

open scoped Ordinal

variable (G : Type u) [Group G]

/-- Iteration of the nilpotent residual, as subgroups of the original group. -/
noncomputable def iteratedResidual : ℕ → Subgroup G
  | 0 => ⊤
  | k + 1 =>
    let Q := iteratedResidual k
    (lowerCentral Q Ordinal.omega0.{u}).map Q.subtype

private noncomputable def relativeFinite (Q : Subgroup G) (n : ℕ) : Subgroup G :=
  (lowerCentral Q (↑(n + 1) : Ordinal.{u})).map Q.subtype

private theorem relativeFinite_zero (Q : Subgroup G) : relativeFinite G Q 0 = Q := by
  simp [relativeFinite, ← MonoidHom.range_eq_map]

private theorem relativeFinite_succ (Q : Subgroup G) (n : ℕ) :
    relativeFinite G Q (n + 1) = ⁅relativeFinite G Q n, Q⁆ := by
  unfold relativeFinite
  rw [Ordinal.natCast_succ, lowerCentral_succ Q _ (by simp), Subgroup.map_commutator]
  simp [← MonoidHom.range_eq_map]

private theorem iteratedResidual_succ (k : ℕ) :
    iteratedResidual G (k + 1) = ⨅ n, relativeFinite G (iteratedResidual G k) n := by
  rw [iteratedResidual, lowerCentral_omega0, Subgroup.map_iInf _ (Subgroup.subtype_injective _)]
  rfl

theorem commutator_rotate_le {A B C N : Subgroup G} [N.Normal]
    (h₁ : ⁅⁅B, C⁆, A⁆ ≤ N) (h₂ : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have hk : q.ker = N := QuotientGroup.ker_mk' _
  rw [← hk, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, Subgroup.map_commutator]
  apply Subgroup.commutator_commutator_eq_bot_of_rotate
  · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, hk]
    exact h₁
  · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, hk]
    exact h₂

private theorem le_lowerCentral_add_mul_omega {N : Subgroup G} {α κ : Ordinal.{u}} (hκ : 0 < κ)
    (h : ∀ n : ℕ, N ≤ lowerCentral G (α + κ * ↑(n + 1))) :
    N ≤ lowerCentral G (α + κ * ω) := by
  have hf := (Ordinal.isNormal_add_right α).comp (Ordinal.isNormal_mul_right hκ)
  have hlim : Order.IsSuccLimit (α + κ * ω) := hf.map_isSuccLimit Ordinal.isSuccLimit_omega0
  rw [lowerCentral_limit G _ hlim]
  refine le_iInf fun β => le_iInf fun hβ => ?_
  have hsup : (⨆ n : ℕ, α + κ * ↑n) = α + κ * ω := Ordinal.apply_omega0_of_isNormal hf
  rw [← hsup, Ordinal.lt_iSup_iff] at hβ
  obtain ⟨n, hn⟩ := hβ
  have hle : (n : Ordinal.{u}) ≤ (↑(n + 1) : Ordinal.{u}) := by simp
  exact (h n).trans (lowerCentral_antitone G (hn.le.trans (hf.monotone hle)))

private theorem relativeFinite_bounds {Q : Subgroup G} {κ : Ordinal.{u}} (hκ : κ ≠ 0)
    (hQ : Q ≤ lowerCentral G κ)
    (hcomm : ∀ α : Ordinal.{u}, α ≠ 0 → ⁅lowerCentral G α, Q⁆ ≤ lowerCentral G (α + κ))
    (n : ℕ) :
    (relativeFinite G Q n ≤ lowerCentral G (κ * ↑(n + 1))) ∧
    (∀ α : Ordinal.{u}, α ≠ 0 →
      ⁅lowerCentral G α, relativeFinite G Q n⁆ ≤ lowerCentral G (α + κ * ↑(n + 1))) := by
  induction n with
  | zero =>
    rw [relativeFinite_zero]
    simpa using And.intro hQ hcomm
  | succ n ih =>
    have hmul : κ * (↑(n + 1 + 1) : Ordinal.{u}) = κ * ↑(n + 1) + κ := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have hmul' : κ + κ * (↑(n + 1) : Ordinal.{u}) = κ * ↑(n + 1 + 1) := by
      calc
        _ = κ * (1 + ↑(n + 1)) := by rw [mul_add, mul_one]
        _ = _ := by rw [Ordinal.one_add_natCast]; rfl
    rw [relativeFinite_succ]
    constructor
    · rw [hmul]
      exact (Subgroup.commutator_mono ih.1 le_rfl).trans
        (hcomm _ (mul_ne_zero hκ (by simp)))
    · intro α hα
      rw [Subgroup.commutator_comm (lowerCentral G α)]
      apply commutator_rotate_le G
      · rw [Subgroup.commutator_comm Q, ← hmul', ← add_assoc]
        exact (Subgroup.commutator_mono (hcomm α hα) le_rfl).trans
          (ih.2 _ (by simp [hα]))
      · rw [hmul, ← add_assoc]
        exact (Subgroup.commutator_mono (ih.2 α hα) le_rfl).trans
          (hcomm _ (by simp [hα]))

/-- Lemma 6.18. Iterated residuals lie at finite powers of omega and their
commutators shift a positive stage by the corresponding ordinal power. -/
theorem iteratedResidual_bounds (k : ℕ) :
    (iteratedResidual G k ≤ lowerCentral G (ω ^ (k : Ordinal.{u}))) ∧
    (∀ α : Ordinal.{u}, α ≠ 0 →
      ⁅lowerCentral G α, iteratedResidual G k⁆ ≤ lowerCentral G (α + ω ^ (k : Ordinal.{u}))) := by
  induction k with
  | zero =>
    simp only [iteratedResidual, Nat.cast_zero, Ordinal.opow_zero, lowerCentral_one, le_refl, true_and]
    intro α hα
    rw [← Order.succ_eq_add_one, lowerCentral_succ G α hα]
  | succ k ih =>
    let κ : Ordinal.{u} := ω ^ (k : Ordinal.{u})
    have hκ : 0 < κ := Ordinal.opow_pos _ Ordinal.omega0_pos
    have hpow : ω ^ (↑(k + 1) : Ordinal.{u}) = κ * ω := by
      rw [Ordinal.natCast_succ, Ordinal.opow_succ]
    have hrel := relativeFinite_bounds G hκ.ne' ih.1 ih.2
    rw [iteratedResidual_succ, hpow]
    constructor
    · refine le_lowerCentral_add_mul_omega G (α := 0) hκ (fun n => ?_) |>.trans_eq ?_
      · rw [zero_add]
        exact (iInf_le _ n).trans (hrel n).1
      · rw [zero_add]
    · intro α hα
      apply le_lowerCentral_add_mul_omega G hκ
      intro n
      exact (Subgroup.commutator_mono le_rfl (iInf_le _ n)).trans ((hrel n).2 α hα)

theorem iteratedResidual_le_derivedSeries (k : ℕ) : iteratedResidual G k ≤ derivedSeries G k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iteratedResidual_succ, derivedSeries_succ]
    have h := iInf_le (relativeFinite G (iteratedResidual G k)) 1
    rw [relativeFinite_succ, relativeFinite_zero] at h
    exact h.trans (Subgroup.commutator_mono ih ih)

/-- The length consequence in Theorem 6.1, given nontriviality of the iterated residuals. -/
theorem omega_opow_omega_le_length_of_iteratedResidual_ne_bot (hG : TransfinitelyNilpotent G)
    (hne : ∀ k, iteratedResidual G k ≠ ⊥) :
    (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≤ transfiniteNilpotencyLength hG := by
  rw [← Ordinal.apply_omega0_of_isNormal (Ordinal.isNormal_opow Ordinal.one_lt_omega0)]
  apply Ordinal.iSup_le
  intro k
  apply le_of_lt (lt_transfiniteNilpotencyLength hG _)
  intro hbot
  exact hne k (le_bot_iff.mp ((iteratedResidual_bounds G k).1.trans hbot.le))

/-- The non-solvability consequence in Theorem 6.1, given the same nontriviality. -/
theorem not_isSolvable_of_iteratedResidual_ne_bot (hne : ∀ k, iteratedResidual G k ≠ ⊥) :
    ¬ IsSolvable G := by
  intro hG
  obtain ⟨k, hk⟩ := hG.solvable
  exact hne k (le_bot_iff.mp ((iteratedResidual_le_derivedSeries G k).trans hk.le))

end HZFormalization
