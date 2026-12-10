import HZFormalization.CompletionSurjectivity
import HZFormalization.FiniteCommutatorCollection
import Mathlib.GroupTheory.Finiteness

/-! # The first infinite stage of localization of a finitely generated group -/

universe u

namespace HZFormalization

variable {G : Type u} [Group G] {k : ℕ}

private noncomputable abbrev projectedUnit (G : Type u) [Group G] (n : ℕ) : G →* FiniteCentralQuotient G n :=
  (completionProjection G n).comp (completionUnit G)

private theorem improve_commutatorProduct (s : Fin k → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (x : Completion G) (n : ℕ) (a : Fin k → G)
    (ha : projectedUnit G (n + 1) (finiteCommutatorProduct s a) = completionProjection G (n + 1) x) :
    ∃ b : Fin k → G, (∀ i, b i * (a i)⁻¹ ∈ lowerCentralSeries G n) ∧
      projectedUnit G (n + 2) (finiteCommutatorProduct s b) = completionProjection G (n + 2) x := by
  let q := projectedUnit G (n + 2)
  obtain ⟨r, hr⟩ := QuotientGroup.mk'_surjective (lowerCentral G (↑(n + 2 + 1) : Ordinal.{0}))
    ((q (finiteCommutatorProduct s a))⁻¹ * completionProjection G (n + 2) x)
  change q r = _ at hr
  have hrn : r ∈ lowerCentralSeries G (n + 1) := by
    apply (completionProjection_unit_eq_one_iff _ _).mp
    have hr' := congrArg (finiteTransition G (show n + 1 ≤ n + 2 by omega)) hr
    change finiteTransition G _ (completionProjection G (n + 2) (completionUnit G r)) =
      finiteTransition G _ ((completionProjection G (n + 2)
        (completionUnit G (finiteCommutatorProduct s a)))⁻¹ * completionProjection G (n + 2) x) at hr'
    rw [map_mul, map_inv, completion_compatible, completion_compatible, completion_compatible] at hr'
    change projectedUnit G (n + 1) r = (projectedUnit G (n + 1) (finiteCommutatorProduct s a))⁻¹ *
      completionProjection G (n + 1) x at hr'
    rw [ha, inv_mul_cancel] at hr'
    exact hr'
  obtain ⟨d, hd, he⟩ := exists_finiteCommutatorProduct_eq s hs n hrn
  refine ⟨a * d, fun i => (inferInstance : (lowerCentralSeries G n).Normal).conj_mem _ (hd i) _, ?_⟩
  change q (finiteCommutatorProduct s (a * d)) = completionProjection G (n + 2) x
  have hmul := finiteCommutatorProduct_mul_right_eq s a d n hd
  change q (finiteCommutatorProduct s (a * d)) =
    q (finiteCommutatorProduct s a) * q (finiteCommutatorProduct s d) at hmul
  change q (finiteCommutatorProduct s d) = q r at he
  rw [hmul, he, hr, mul_inv_cancel_left]

/-- An element in the kernel of the abelianization-stage projection is a finite
product of commutators with the original generators. -/
theorem exists_completion_finiteCommutatorProduct (s : Fin k → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (x : Completion G)
    (hx : completionProjection G 1 x = 1) :
    ∃ b : Fin k → Completion G, finiteCommutatorProduct (completionUnit G ∘ s) b = x := by
  let Approx (n : ℕ) := {a : Fin k → G // projectedUnit G (n + 1) (finiteCommutatorProduct s a) =
    completionProjection G (n + 1) x}
  have hbase : projectedUnit G 1 (finiteCommutatorProduct s 1) = completionProjection G 1 x := by
    rw [hx]
    simp [finiteCommutatorProduct, List.ofFn_const]
  let step (n : ℕ) (a : Approx n) := improve_commutatorProduct s hs x n a.val a.property
  let a : ∀ n, Approx n := Nat.rec ⟨1, hbase⟩ (fun n a => ⟨(step n a).choose, (step n a).choose_spec.2⟩)
  have hstep (i : Fin k) (n : ℕ) : (a (n + 1)).val i * ((a n).val i)⁻¹ ∈ lowerCentralSeries G n :=
    (step n (a n)).choose_spec.1 i
  let b (i : Fin k) := completionOfCorrections (fun n => (a n).val i) (hstep i)
  refine ⟨b, completion_ext G fun n => ?_⟩
  rw [map_finiteCommutatorProduct]
  have hb : completionProjection G n ∘ b = projectedUnit G n ∘ (a n).val := by
    funext i
    exact completionProjection_ofCorrections (fun m => (a m).val i) (hstep i) n
  rw [hb]
  have ha := congrArg (finiteTransition G (Nat.le_succ n)) (a n).property
  change finiteTransition G _ (completionProjection G (n + 1) (completionUnit G
    (finiteCommutatorProduct s (a n).val))) = finiteTransition G _ (completionProjection G (n + 1) x) at ha
  rw [completion_compatible, completion_compatible] at ha
  rw [← ha]
  exact (map_finiteCommutatorProduct (projectedUnit G n) s (a n).val).symm

/-- A finitely generated group surjects onto the abelianization of its completion. -/
theorem completionUnit_abelianization_surjective (G : Type u) [Group G] [Group.FG G] :
    Function.Surjective (Abelianization.map (completionUnit G)) := by
  obtain ⟨S, hS, hfinite⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  letI : Fintype S := hfinite.fintype
  let e := (Fintype.equivFin S).symm
  let s : Fin (Fintype.card S) → G := Subtype.val ∘ e
  have hs : Subgroup.closure (Set.range s) = ⊤ := by
    have h : Set.range s = S := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property,
        fun hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
    rwa [h]
  intro c
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator (Completion G)) c
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (lowerCentral G (2 : Ordinal.{0}))
    (completionProjection G 1 x)
  let z := x * (completionUnit G g)⁻¹
  have hz : completionProjection G 1 z = 1 := by
    rw [show z = x * (completionUnit G g)⁻¹ from rfl, map_mul, map_inv]
    change completionProjection G 1 x * (projectedUnit G 1 g)⁻¹ = 1
    rw [show projectedUnit G 1 g = completionProjection G 1 x from hg, mul_inv_cancel]
  obtain ⟨b, hb⟩ := exists_completion_finiteCommutatorProduct s hs z hz
  have hzcomm : z ∈ commutator (Completion G) := by
    rw [← hb, ← lowerCentralSeries_one]
    exact finiteCommutatorProduct_mem (completionUnit G ∘ s) b 0 (fun _ => by simp)
  have hzab : Abelianization.of z = 1 := (QuotientGroup.eq_one_iff _).mpr hzcomm
  change Abelianization.of (x * (completionUnit G g)⁻¹) = 1 at hzab
  rw [map_mul, map_inv, mul_inv_eq_one] at hzab
  exact ⟨Abelianization.of g, (Abelianization.map_of _ g).trans hzab.symm⟩

/-- The abelianization-stage projection splits the map on abelianizations. -/
theorem completionUnit_abelianization_injective (G : Type u) [Group G] :
    Function.Injective (Abelianization.map (completionUnit G)) := by
  let N := lowerCentral G (↑(1 + 1 : ℕ) : Ordinal.{0})
  have hN : N ≤ (Abelianization.of : G →* Abelianization G).ker := by
    rw [Abelianization.ker_of]
    change lowerCentral G (↑(1 + 1 : ℕ) : Ordinal.{0}) ≤ commutator G
    rw [lowerCentral_natCast_succ, lowerCentralSeries_one]
  let p := (QuotientGroup.lift N Abelianization.of hN).comp (completionProjection G 1)
  have hl : Function.LeftInverse (Abelianization.lift p) (Abelianization.map (completionUnit G)) := by
    intro a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) a
    rfl
  exact hl.injective

theorem completionUnit_abelianization_bijective (G : Type u) [Group G] [Group.FG G] :
    Function.Bijective (Abelianization.map (completionUnit G)) :=
  ⟨completionUnit_abelianization_injective G, completionUnit_abelianization_surjective G⟩

theorem integralHomologyMap_one_completionUnit_bijective (G : Type u) [Group G] [Group.FG G] :
    Function.Bijective (integralHomologyMap (completionUnit G) 1) :=
  (integralHomologyMap_one_bijective_iff _).mpr (completionUnit_abelianization_bijective G)

/-- The comparison with the pronilpotent completion for a finitely generated source. -/
noncomputable def IsHZLocalization.omegaStageEquivCompletion [Group.FG G]
    {L : Type u} [Group L] {η : G →* L} (hη : IsHZLocalization η) :
    LowerCentralQuotient L Ordinal.omega0.{0} ≃* Completion G :=
  MulEquiv.ofBijective hη.omegaStageToCompletion ⟨hη.omegaStageToCompletion_injective,
    hη.omegaStageToCompletion_surjective_of_abelianization (completionUnit_abelianization_surjective G)⟩

end HZFormalization
