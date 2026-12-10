import HZFormalization.IteratedResidual
import HZFormalization.SurfaceRelation

/-! # Weighted commutator identities in finite lower central quotients -/

namespace HZFormalization

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Commutators add weights in the one-based series. This is the zero-based version. -/
theorem lowerCentralSeries_commutator_le (n m : ℕ) :
    ⁅lowerCentralSeries G n, lowerCentralSeries G m⁆ ≤ lowerCentralSeries G (n + m + 1) := by
  induction m generalizing n with
  | zero => exact le_rfl
  | succ m ih =>
    change ⁅lowerCentralSeries G n, ⁅lowerCentralSeries G m, (⊤ : Subgroup G)⁆⁆ ≤ _
    rw [Subgroup.commutator_comm (lowerCentralSeries G n)]
    apply commutator_rotate_le G
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G)]
      change ⁅lowerCentralSeries G (n + 1), lowerCentralSeries G m⁆ ≤ _
      rw [show n + (m + 1) + 1 = (n + 1) + m + 1 by omega]
      exact ih (n + 1)
    · rw [show n + (m + 1) + 1 = (n + m + 1) + 1 by omega]
      exact Subgroup.commutator_mono (ih n) le_rfl

theorem commutator_mem_lowerCentralSeries_add {n m : ℕ} {a b : G}
    (ha : a ∈ lowerCentralSeries G n) (hb : b ∈ lowerCentralSeries G m) :
    ⁅a, b⁆ ∈ lowerCentralSeries G (n + m + 1) :=
  lowerCentralSeries_commutator_le n m (Subgroup.commutator_mem_commutator ha hb)

private theorem conjugate_eq_of_commute (a b : G) (h : Commute a b) : a * b * a⁻¹ = b := by
  rw [h.eq, mul_inv_cancel_right]

theorem commutator_mul_left_identity (a b c : G) :
    ⁅a * b, c⁆ = (a * ⁅b, c⁆ * a⁻¹) * ⁅a, c⁆ := by
  simp only [commutatorElement_def]
  group

theorem commutator_mul_right_identity (a b c : G) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by
  simp only [commutatorElement_def]
  group

private theorem commutator_inv_left_of_central (a b : G)
    (h : ⁅a, b⁆ ∈ Subgroup.center G) : ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
  calc
    _ = a⁻¹ * ⁅a, b⁆⁻¹ * a := by
      simp only [commutatorElement_def]
      group
    _ = _ := by
      rw [Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem h) a⁻¹, inv_mul_cancel_right]

private theorem commutator_inv_right_of_central (a b : G)
    (h : ⁅a, b⁆ ∈ Subgroup.center G) : ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := by
  calc
    _ = b⁻¹ * ⁅a, b⁆⁻¹ * b := by
      simp only [commutatorElement_def]
      group
    _ = _ := by
      rw [Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem h) b⁻¹, inv_mul_cancel_right]

/-- Conjugating a commutator by an element with central first-order corrections gives the
usual derivation formula. The hypotheses record precisely the commutations used. -/
private theorem commutator_derivation_of_central (a b c : G)
    (hAB : Commute ⁅c, a⁆ ⁅c, b⁆) (hAC : Commute ⁅c, a⁆ ⁅a, b⁆)
    (hBC : Commute ⁅c, b⁆ ⁅a, b⁆) (hF : ⁅⁅c, a⁆, b⁆ ∈ Subgroup.center G)
    (hE : ⁅a, ⁅c, b⁆⁆ ∈ Subgroup.center G) :
    ⁅⁅a, b⁆, c⁆ = ⁅⁅a, c⁆, b⁆ * ⁅a, ⁅b, c⁆⁆ := by
  let A := ⁅c, a⁆
  let B := ⁅c, b⁆
  let C := ⁅a, b⁆
  let F := ⁅A, b⁆
  let E := ⁅a, B⁆
  have hcommAB : ⁅A, B⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr hAB
  have h1 : ⁅A * a, B⁆ = E := by
    rw [commutator_mul_left_identity, hcommAB, mul_one]
    exact conjugate_eq_of_commute A E (Subgroup.mem_center_iff.mp hE A)
  have h2 : ⁅A * a, b⁆ = C * F := by
    rw [commutator_mul_left_identity, conjugate_eq_of_commute A C hAC]
  have h3 : B * ⁅A * a, b⁆ * B⁻¹ = C * F := by
    rw [h2]
    exact conjugate_eq_of_commute B (C * F) (hBC.mul_right (Subgroup.mem_center_iff.mp hF B))
  have h4 : c * C * c⁻¹ = E * (C * F) := by
    calc
      _ = ⁅A * a, B * b⁆ := by
        simp only [A, B, C, commutatorElement_def]
        group
      _ = _ := by rw [commutator_mul_right_identity, h1, h3]
  have hE' : ⁅a, B⁻¹⁆ = E⁻¹ := commutator_inv_right_of_central a B hE
  have hF' : ⁅A⁻¹, b⁆ = F⁻¹ := commutator_inv_left_of_central A b hF
  change ⁅C, c⁆ = ⁅⁅a, c⁆, b⁆ * ⁅a, ⁅b, c⁆⁆
  rw [← commutatorElement_inv c a, ← commutatorElement_inv c b]
  change ⁅C, c⁆ = ⁅A⁻¹, b⁆ * ⁅a, B⁻¹⁆
  rw [hF', hE']
  calc
    ⁅C, c⁆ = C * (c * C * c⁻¹)⁻¹ := by
      simp only [commutatorElement_def]
      group
    _ = C * (E * (C * F))⁻¹ := by rw [h4]
    _ = F⁻¹ * E⁻¹ := by
      simp only [mul_inv_rev, ← mul_assoc]
      rw [Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hF) C,
        mul_inv_cancel_right]

/-- The Jacobi derivation rule for weighted elements in the finite quotient where all
commutators of greater weight vanish. No graded Lie ring structure is required. -/
theorem finiteQuotient_commutator_derivation {i j k : ℕ} {a b c : G}
    (ha : a ∈ lowerCentralSeries G i) (hb : b ∈ lowerCentralSeries G j)
    (hc : c ∈ lowerCentralSeries G k) :
    completionProjection G (i + j + k + 3) (completionUnit G ⁅⁅a, b⁆, c⁆) =
      completionProjection G (i + j + k + 3) (completionUnit G (⁅⁅a, c⁆, b⁆ * ⁅a, ⁅b, c⁆⁆)) := by
  let Q := FiniteCentralQuotient G (i + j + k + 3)
  let q : G →* Q := (completionProjection G (i + j + k + 3)).comp (completionUnit G)
  have hcomm {u v : G} {m n : ℕ} (hu : u ∈ lowerCentralSeries G m)
      (hv : v ∈ lowerCentralSeries G n) (h : i + j + k + 3 ≤ m + n + 1) :
      Commute (q u) (q v) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (completionProjection_unit_eq_one_iff _ _).mpr
      (lowerCentralSeries_antitone h (commutator_mem_lowerCentralSeries_add hu hv))
  have hcen {u v : G} {m n : ℕ} (hu : u ∈ lowerCentralSeries G m)
      (hv : v ∈ lowerCentralSeries G n) (h : i + j + k + 2 ≤ m + n + 1) :
      ⁅q u, q v⁆ ∈ Subgroup.center Q := by
    rw [← map_commutatorElement]
    exact completionProjection_unit_mem_center (i + j + k + 2)
      (lowerCentralSeries_antitone h (commutator_mem_lowerCentralSeries_add hu hv))
  have hca := commutator_mem_lowerCentralSeries_add hc ha
  have hcb := commutator_mem_lowerCentralSeries_add hc hb
  have hab := commutator_mem_lowerCentralSeries_add ha hb
  change q ⁅⁅a, b⁆, c⁆ = q (⁅⁅a, c⁆, b⁆ * ⁅a, ⁅b, c⁆⁆)
  simp only [map_mul, map_commutatorElement]
  apply commutator_derivation_of_central
  · simpa only [map_commutatorElement] using hcomm hca hcb (by omega)
  · simpa only [map_commutatorElement] using hcomm hca hab (by omega)
  · simpa only [map_commutatorElement] using hcomm hcb hab (by omega)
  · simpa only [map_commutatorElement] using hcen hca hb (by omega)
  · simpa only [map_commutatorElement] using hcen ha hcb (by omega)

end HZFormalization
