import HZFormalization.GradedCommutator
import Mathlib.Algebra.BigOperators.Fin

/-! # Collecting commutators on a finite list of generators -/

namespace HZFormalization

open scoped BigOperators commutatorElement

variable {G : Type*} [Group G] {k : ℕ}

/-- An ordered product with one commutator for each entry of the generator tuple. -/
def finiteCommutatorProduct (s a : Fin k → G) : G :=
  (List.ofFn fun i => ⁅a i, s i⁆).prod

theorem map_finiteCommutatorProduct {H : Type*} [Group H] (f : G →* H)
    (s a : Fin k → G) :
    f (finiteCommutatorProduct s a) = finiteCommutatorProduct (f ∘ s) (f ∘ a) := by
  simp only [finiteCommutatorProduct, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement]

theorem finiteCommutatorProduct_mem (s a : Fin k → G) (n : ℕ)
    (ha : ∀ i, a i ∈ lowerCentralSeries G n) :
    finiteCommutatorProduct s a ∈ lowerCentralSeries G (n + 1) := by
  apply (lowerCentralSeries G (n + 1)).list_prod_mem
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact Subgroup.commutator_mem_commutator (ha i) (Subgroup.mem_top (s i))

private theorem commutator_mul_left_of_central (a d b : G)
    (hd : ⁅d, b⁆ ∈ Subgroup.center G) : ⁅a * d, b⁆ = ⁅a, b⁆ * ⁅d, b⁆ := by
  calc
    _ = a * ⁅d, b⁆ * a⁻¹ * ⁅a, b⁆ := by
      simp only [commutatorElement_def]
      group
    _ = ⁅d, b⁆ * ⁅a, b⁆ := by
      rw [Subgroup.mem_center_iff.mp hd a, mul_inv_cancel_right]
    _ = _ := (Subgroup.mem_center_iff.mp hd _).symm

private theorem commutator_mul_right_of_central (a b c : G)
    (hc : ⁅a, c⁆ ∈ Subgroup.center G) : ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  calc
    _ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by
      simp only [commutatorElement_def]
      group
    _ = _ := by rw [Subgroup.mem_center_iff.mp hc b, mul_inv_cancel_right]

private theorem list_ofFn_prod_mul_of_central (a d : Fin k → G)
    (hd : ∀ i, d i ∈ Subgroup.center G) :
    (List.ofFn fun i => a i * d i).prod = (List.ofFn a).prod * (List.ofFn d).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htail := ih (fun i => a i.succ) (fun i => d i.succ) (fun i => hd i.succ)
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, htail]
    simp only [mul_assoc]
    rw [← mul_assoc (d 0), ← Subgroup.mem_center_iff.mp (hd 0) (List.ofFn fun i => a i.succ).prod,
      mul_assoc]

private theorem projected_commutator_mem_center (n : ℕ) {a : G}
    (ha : a ∈ lowerCentralSeries G n) (b : G) :
    ⁅completionProjection G (n + 2) (completionUnit G a),
      completionProjection G (n + 2) (completionUnit G b)⁆ ∈
      Subgroup.center (FiniteCentralQuotient G (n + 2)) := by
  let q := (completionProjection G (n + 2)).comp (completionUnit G)
  change ⁅q a, q b⁆ ∈ _
  rw [← map_commutatorElement]
  exact completionProjection_unit_mem_center (n + 1)
    (commutator_mem_lowerCentralSeries_add (n := n) (m := 0) ha (Subgroup.mem_top b))

/-- Multiplying the first entries by deep corrections multiplies their collected commutators
in the next quotient, even when the original first entries are arbitrary. -/
theorem finiteCommutatorProduct_mul_right_eq (s a d : Fin k → G) (n : ℕ)
    (hd : ∀ i, d i ∈ lowerCentralSeries G n) :
    completionProjection G (n + 2) (completionUnit G (finiteCommutatorProduct s (a * d))) =
      completionProjection G (n + 2) (completionUnit G (finiteCommutatorProduct s a)) *
      completionProjection G (n + 2) (completionUnit G (finiteCommutatorProduct s d)) := by
  let q := (completionProjection G (n + 2)).comp (completionUnit G)
  change q (finiteCommutatorProduct s (a * d)) =
    q (finiteCommutatorProduct s a) * q (finiteCommutatorProduct s d)
  have h (i : Fin k) : ⁅q ((a * d) i), q (s i)⁆ =
      ⁅q (a i), q (s i)⁆ * ⁅q (d i), q (s i)⁆ := by
    rw [Pi.mul_apply, map_mul]
    exact commutator_mul_left_of_central _ _ _ (projected_commutator_mem_center n (hd i) _)
  simp only [finiteCommutatorProduct, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement, h]
  exact list_ofFn_prod_mul_of_central _ _ (fun i => projected_commutator_mem_center n (hd i) (s i))

/-- Each element of a positive lower central term has a representative modulo the next term
with exactly one commutator for each generator. The first entries lie one stage earlier. -/
theorem exists_finiteCommutatorProduct_eq (s : Fin k → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (n : ℕ) {x : G}
    (hx : x ∈ lowerCentralSeries G (n + 1)) :
    ∃ a : Fin k → G, (∀ i, a i ∈ lowerCentralSeries G n) ∧
      completionProjection G (n + 2) (completionUnit G (finiteCommutatorProduct s a)) =
        completionProjection G (n + 2) (completionUnit G x) := by
  let Q := FiniteCentralQuotient G (n + 2)
  let C := Subgroup.center Q
  let A := lowerCentralSeries G n
  let q : G →* Q := (completionProjection G (n + 2)).comp (completionUnit G)
  let bracket (a : A) (b : G) : C :=
    ⟨⁅q (a : G), q b⁆, projected_commutator_mem_center n a.property b⟩
  let F : (Fin k → A) →* C :=
    { toFun a := ∏ i, bracket (a i) (s i)
      map_one' := by
        have h (i : Fin k) : bracket (1 : A) (s i) = 1 := by
          apply Subtype.ext
          change ⁅q 1, q (s i)⁆ = 1
          simp
        simp [h]
      map_mul' a d := by
        change (∏ i, bracket (a i * d i) (s i)) =
          (∏ i, bracket (a i) (s i)) * ∏ i, bracket (d i) (s i)
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        apply Subtype.ext
        change ⁅q ((a i : G) * (d i : G)), q (s i)⁆ =
          ⁅q (a i : G), q (s i)⁆ * ⁅q (d i : G), q (s i)⁆
        rw [map_mul]
        exact commutator_mul_left_of_central _ _ _ (projected_commutator_mem_center n (d i).property _) }
  let f := C.subtype.comp F
  have hspan : lowerCentralSeries G (n + 1) ≤ f.range.comap q := by
    change ⁅A, (⊤ : Subgroup G)⁆ ≤ f.range.comap q
    apply Subgroup.commutator_le.mpr
    intro a ha b _
    let a' : A := ⟨a, ha⟩
    let r : G →* C :=
      { toFun := bracket a'
        map_one' := by
          apply Subtype.ext
          change ⁅q a, q 1⁆ = 1
          simp
        map_mul' u v := by
          apply Subtype.ext
          change ⁅q a, q (u * v)⁆ = ⁅q a, q u⁆ * ⁅q a, q v⁆
          rw [map_mul]
          exact commutator_mul_right_of_central _ _ _ (projected_commutator_mem_center n ha _) }
    let p := C.subtype.comp r
    have hgen : Subgroup.closure (Set.range s) ≤ f.range.comap p := by
      apply (f.range.comap p).closure_le.mpr
      rintro _ ⟨i, rfl⟩
      let single := Pi.mulSingle (M := fun _ => A) i a'
      refine ⟨single, ?_⟩
      change C.subtype (F single) = C.subtype (r (s i))
      apply congrArg C.subtype
      change (∏ j, bracket (single j) (s j)) = bracket a' (s i)
      rw [Finset.prod_eq_single i]
      · rw [show single i = a' from Pi.mulSingle_eq_same (M := fun _ : Fin k => A) i a']
      · intro j _ hji
        rw [show single j = 1 from Pi.mulSingle_eq_of_ne (M := fun _ : Fin k => A) hji a']
        apply Subtype.ext
        change ⁅q 1, q (s j)⁆ = 1
        simp
      · simp
    have hb := hgen (hs.symm ▸ Subgroup.mem_top b)
    change q ⁅a, b⁆ ∈ f.range
    simpa only [Subgroup.mem_comap, p, r, bracket, MonoidHom.comp_apply,
      Subgroup.coe_subtype, ← map_commutatorElement] using hb
  obtain ⟨a, ha⟩ := hspan hx
  refine ⟨fun i => (a i : G), fun i => (a i).property, ?_⟩
  change q (finiteCommutatorProduct s (fun i => (a i : G))) = q x
  change f a = q x at ha
  rw [← ha]
  change q (finiteCommutatorProduct s (fun i => (a i : G))) =
    C.subtype (∏ i, bracket (a i) (s i))
  rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  simp only [finiteCommutatorProduct, map_list_prod, List.map_ofFn]
  congr 2

end HZFormalization
