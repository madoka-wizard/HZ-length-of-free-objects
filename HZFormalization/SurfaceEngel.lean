import HZFormalization.GradedCommutator
import HZFormalization.SurfacePair
import HZFormalization.WreathLaurentGraded

/-! # The group Engel congruence for the prescribed surface correction -/

namespace HZFormalization

open scoped commutatorElement

private theorem alternating_product_telescope {A : Type*} [Group A]
    (t : ℕ → A) (n : ℕ) (hcomm : ∀ i, Commute (t i) (t (i + 1))) :
    ((List.range n).map fun i => (t i * t (i + 1)) ^ ((-1 : ℤ) ^ i)).prod =
      t 0 * (t n ^ ((-1 : ℤ) ^ n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, (hcomm n).mul_zpow, pow_succ, mul_neg, mul_one, zpow_neg, inv_inv]
    group

variable {G : Type*} [Group G]

/-- The alternating product of commutators that realizes the even Engel correction. -/
def rightEngelCorrection (a b : G) (n : ℕ) : G :=
  ((List.range n).map fun i =>
    ⁅rightEngel a b (2 * n - (i + 1)), rightEngel a b i⁆ ^ ((-1 : ℤ) ^ i)).prod

private theorem rightEngelCorrection_factor_mem (a b : G) (n i : ℕ) :
    ⁅rightEngel a b (2 * n - (i + 1)), rightEngel a b i⁆ ∈ lowerCentralSeries G (2 * n) :=
  lowerCentralSeries_antitone (by omega) (commutator_mem_lowerCentralSeries_add
    (rightEngel_mem_lowerCentralSeries a b (2 * n - (i + 1)))
    (rightEngel_mem_lowerCentralSeries a b i))

theorem rightEngelCorrection_mem_lowerCentralSeries (a b : G) (n : ℕ) :
    rightEngelCorrection a b n ∈ lowerCentralSeries G (2 * n) := by
  apply (lowerCentralSeries G (2 * n)).list_prod_mem
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  exact (lowerCentralSeries G (2 * n)).zpow_mem (rightEngelCorrection_factor_mem a b n i) _

/-- Group form of the even Engel identity, modulo the next finite lower central term. -/
theorem finiteQuotient_rightEngel_even_identity (a b : G) (n : ℕ) :
    completionProjection G (2 * n + 2) (completionUnit G ⁅rightEngel a b (2 * n), a⁆) =
      completionProjection G (2 * n + 2) (completionUnit G ⁅rightEngelCorrection a b n, b⁆) := by
  let Q := FiniteCentralQuotient G (2 * n + 2)
  let q : G →* Q := (completionProjection G (2 * n + 2)).comp (completionUnit G)
  let N := lowerCentralSeries G (2 * n)
  let t (i : ℕ) : Subgroup.center Q :=
    ⟨q ⁅rightEngel a b (2 * n - i), rightEngel a b i⁆,
      completionProjection_unit_mem_center (2 * n + 1) (lowerCentralSeries_antitone (by omega)
        (commutator_mem_lowerCentralSeries_add (rightEngel_mem_lowerCentralSeries a b (2 * n - i))
          (rightEngel_mem_lowerCentralSeries a b i)))⟩
  let z (i : ℕ) : N := ⟨⁅rightEngel a b (2 * n - (i + 1)), rightEngel a b i⁆,
    rightEngelCorrection_factor_mem a b n i⟩
  have hcent (g : N) : ⁅q (g : G), q b⁆ ∈ Subgroup.center Q := by
    rw [← map_commutatorElement]
    exact completionProjection_unit_mem_center (2 * n + 1)
      (Subgroup.commutator_mem_commutator g.property (Subgroup.mem_top b))
  let D : N →* Q :=
    { toFun g := q ⁅(g : G), b⁆
      map_one' := by simp
      map_mul' := by
        intro g h
        change q ⁅(g : G) * (h : G), b⁆ = q ⁅(g : G), b⁆ * q ⁅(h : G), b⁆
        simp only [map_mul, map_commutatorElement]
        exact commutator_mul_left_of_central _ _ _ (hcent h) }
  have hder (i : ℕ) (hi : i < n) : D (z i) = (t i : Q) * (t (i + 1) : Q) := by
    let l := 2 * n - (i + 1)
    have hb0 : b ∈ lowerCentralSeries G 0 := by simp
    have h := finiteQuotient_commutator_derivation (rightEngel_mem_lowerCentralSeries a b l)
      (rightEngel_mem_lowerCentralSeries a b i) hb0
    rw [show l + i + 0 + 3 = 2 * n + 2 by dsimp [l]; omega] at h
    change q ⁅⁅rightEngel a b l, rightEngel a b i⁆, b⁆ = q
      (⁅rightEngel a b (l + 1), rightEngel a b i⁆ *
        ⁅rightEngel a b l, rightEngel a b (i + 1)⁆) at h
    change q ⁅⁅rightEngel a b l, rightEngel a b i⁆, b⁆ =
      q ⁅rightEngel a b (2 * n - i), rightEngel a b i⁆ *
        q ⁅rightEngel a b l, rightEngel a b (i + 1)⁆
    rw [← map_mul, show 2 * n - i = l + 1 by dsimp [l]; omega]
    exact h
  have ht : (t n : Q) = 1 := by
    change q ⁅rightEngel a b (2 * n - n), rightEngel a b n⁆ = 1
    rw [show 2 * n - n = n by omega, commutatorElement_self, map_one]
  have htel := alternating_product_telescope (fun i => (t i : Q)) n
    (fun i => Subgroup.mem_center_iff.mp (t (i + 1)).property _)
  change ((List.range n).map fun i => ((t i : Q) * (t (i + 1) : Q)) ^ ((-1 : ℤ) ^ i)).prod =
    (t 0 : Q) * ((t n : Q) ^ ((-1 : ℤ) ^ n))⁻¹ at htel
  rw [ht, one_zpow, inv_one, mul_one] at htel
  let zprod : N := ((List.range n).map fun i => z i ^ ((-1 : ℤ) ^ i)).prod
  have hzprod : (zprod : G) = rightEngelCorrection a b n := by
    change N.subtype zprod = _
    simp only [zprod, map_list_prod, List.map_map, Function.comp_def, map_zpow]
    rfl
  change q ⁅rightEngel a b (2 * n), a⁆ = q ⁅rightEngelCorrection a b n, b⁆
  rw [← hzprod]
  change (t 0 : Q) = D zprod
  simp only [zprod, map_list_prod, List.map_map, Function.comp_def, map_zpow]
  rw [← htel]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  rw [hder i (List.mem_range.mp hi)]

/-- The alternating correction has trivial lamp image because each of its commutators
is between lamps. -/
theorem map_rightEngelCorrection_eq_one (f : G →* IntegralWreath) {a b : G}
    (ha : f a = wreathLamp) (hb : f b = wreathShift) (n : ℕ) :
    f (rightEngelCorrection a b n) = 1 := by
  unfold rightEngelCorrection
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def, map_zpow, map_commutatorElement, map_rightEngel, ha, hb]
  have hcomm (i j : ℕ) : ⁅rightEngel wreathLamp wreathShift i, rightEngel wreathLamp wreathShift j⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr
      (wreath_commute_lamps (wreath_rightEngel_right i) (wreath_rightEngel_right j))
  simp [hcomm]

end HZFormalization
