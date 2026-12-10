import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Int.TypeTags

namespace HZFormalization

noncomputable section

/-- The additive group of finitely supported integral lamps on an infinite cyclic group. -/
abbrev Lamps := ℤ →₀ ℤ

/-- Translation of lamp positions by the cyclic coordinate. -/
def lampShift : Multiplicative ℤ →* MulAut (Multiplicative Lamps) where
  toFun n := (Finsupp.domCongr (Equiv.addLeft n.toAdd)).toMultiplicative
  map_one' := by
    ext f i
    simp [Finsupp.domCongr, Equiv.addLeft]
  map_mul' n m := by
    ext f i
    simp [Finsupp.domCongr, Equiv.addLeft, add_assoc]

/-- The restricted integral wreath product, modeled by finitely supported lamps. -/
abbrev IntegralWreath := Multiplicative Lamps ⋊[lampShift] Multiplicative ℤ

/-- The shift generator of the integral wreath product. -/
def wreathShift : IntegralWreath := SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- A single lamp of value one at position zero. -/
def wreathLamp : IntegralWreath := SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single 0 1))

@[simp]
theorem lampShift_apply (n : Multiplicative ℤ) (f : Lamps) (i : ℤ) :
    ((lampShift n) (Multiplicative.ofAdd f)).toAdd i = f (i - n.toAdd) := by
  change Finsupp.equivMapDomain (Equiv.addLeft n.toAdd) f i = _
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_equiv_apply]
  simp [Equiv.addLeft, sub_eq_add_neg, add_comm]

@[simp]
theorem lampShift_single (n : Multiplicative ℤ) (i c : ℤ) :
    (lampShift n) (Multiplicative.ofAdd (Finsupp.single i c)) =
      Multiplicative.ofAdd (Finsupp.single (n.toAdd + i) c) := by
  simp [lampShift, Finsupp.domCongr, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_single]

/-- Conjugating a lamp by a power of the shift moves it to that position. -/
theorem shift_conjugate_lamp (i : ℤ) :
    wreathShift ^ i * wreathLamp * (wreathShift ^ i)⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single i 1)) := by
  have hi : wreathShift ^ i =
      SemidirectProduct.inr (Multiplicative.ofAdd i) := by
    simp [wreathShift, ← map_zpow, ← Int.ofAdd_mul]
  rw [hi, wreathLamp, ← map_inv, ← SemidirectProduct.inl_aut]
  simp

/-- The shift and the lamp generate every finitely supported integral lamp configuration. -/
theorem wreath_lamps_mem_closure (f : Lamps) :
    SemidirectProduct.inl (Multiplicative.ofAdd f) ∈
      Subgroup.closure ({wreathShift, wreathLamp} : Set IntegralWreath) := by
  let H : Subgroup IntegralWreath := Subgroup.closure {wreathShift, wreathLamp}
  have hs : wreathShift ∈ H := Subgroup.subset_closure (by simp)
  have hl : wreathLamp ∈ H := Subgroup.subset_closure (by simp)
  have hsingle (i c : ℤ) :
      SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single i c)) ∈ H := by
    have hpos : SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single i 1)) ∈ H := by
      rw [← shift_conjugate_lamp]
      exact H.mul_mem (H.mul_mem (H.zpow_mem hs i) hl) (H.inv_mem (H.zpow_mem hs i))
    have hpow := H.zpow_mem hpos c
    have hpower : Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) ^ c =
        Multiplicative.ofAdd (Finsupp.single i c) := by
      apply Multiplicative.toAdd.injective
      change c • Finsupp.single i (1 : ℤ) = Finsupp.single i c
      have h := (map_zsmul (Finsupp.singleAddHom i) c (1 : ℤ)).symm
      change _ = Finsupp.single i (c • (1 : ℤ)) at h
      rwa [Int.zsmul_eq_mul, mul_one] at h
    rwa [← map_zpow, hpower] at hpow
  induction f using Finsupp.induction with
  | zero => exact H.one_mem
  | @single_add i c f _ _ ih =>
    change SemidirectProduct.inl (φ := lampShift)
      (Multiplicative.ofAdd (Finsupp.single i c) * Multiplicative.ofAdd f) ∈ H
    rw [map_mul]
    exact H.mul_mem (hsingle i c) ih

/-- The restricted integral wreath product is two-generated. -/
theorem wreath_closure_generators :
    Subgroup.closure ({wreathShift, wreathLamp} : Set IntegralWreath) = ⊤ := by
  apply top_unique
  intro g _
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  apply Subgroup.mul_mem
  · exact wreath_lamps_mem_closure g.left.toAdd
  · have hs : wreathShift ∈ Subgroup.closure ({wreathShift, wreathLamp} : Set IntegralWreath) :=
      Subgroup.subset_closure (by simp)
    have hpow := Subgroup.zpow_mem _ hs g.right.toAdd
    simpa [wreathShift, ← map_zpow, ← Int.ofAdd_mul] using hpow

instance : Group.FG IntegralWreath :=
  Group.fg_iff.mpr ⟨{wreathShift, wreathLamp}, wreath_closure_generators, Set.toFinite _⟩

/-- A semidirect product of abelian groups has trivial second derived subgroup. -/
theorem semidirect_derivedSeries_two_eq_bot {N G : Type*} [CommGroup N] [CommGroup G]
    (action : G →* MulAut N) : derivedSeries (N ⋊[action] G) 2 = ⊥ := by
  apply le_bot_iff.mp
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have hxright : x.right = 1 :=
    Abelianization.commutator_subset_ker SemidirectProduct.rightHom hx
  have hyright : y.right = 1 :=
    Abelianization.commutator_subset_ker SemidirectProduct.rightHom hy
  apply Subgroup.mem_bot.mpr
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  ext <;> simp [hxright, hyright, mul_comm]

/-- The integral wreath product is metabelian. -/
theorem wreath_derivedSeries_two_eq_bot : derivedSeries IntegralWreath 2 = ⊥ :=
  semidirect_derivedSeries_two_eq_bot lampShift

instance : IsSolvable IntegralWreath := ⟨⟨2, wreath_derivedSeries_two_eq_bot⟩⟩

/-- The free metabelian quotient on the specified generator type. -/
abbrev FreeMetabelian (α : Type*) := FreeGroup α ⧸ derivedSeries (FreeGroup α) 2

/-- Every map to a metabelian group factors through the free metabelian quotient. -/
def freeMetabelianLift {α H : Type*} [Group H] (f : FreeGroup α →* H)
    (hH : derivedSeries H 2 = ⊥) : FreeMetabelian α →* H :=
  QuotientGroup.lift _ f (by
    apply (Subgroup.map_eq_bot_iff _).mp
    apply le_bot_iff.mp
    exact (map_derivedSeries_le_derivedSeries f 2).trans hH.le)

@[simp]
theorem freeMetabelianLift_mk {α H : Type*} [Group H] (f : FreeGroup α →* H)
    (hH : derivedSeries H 2 = ⊥) (g : FreeGroup α) :
    freeMetabelianLift f hH (QuotientGroup.mk g) = f g := rfl

theorem freeMetabelianLift_surjective {α H : Type*} [Group H] (f : FreeGroup α →* H)
    (hH : derivedSeries H 2 = ⊥) (hf : Function.Surjective f) :
    Function.Surjective (freeMetabelianLift f hH) := by
  intro y
  obtain ⟨g, rfl⟩ := hf y
  exact ⟨QuotientGroup.mk g, rfl⟩

/-- Images of the standard basis used for the free-to-wreath epimorphism. -/
def freeWreathGenerator {r : ℕ} (i : Fin r) : IntegralWreath :=
  if i.val = 0 then wreathShift else if i.val = 1 then wreathLamp else 1

/-- The canonical homomorphism sending the first two free generators to shift and lamp. -/
def freeWreathMap (r : ℕ) : FreeGroup (Fin r) →* IntegralWreath :=
  FreeGroup.lift freeWreathGenerator

/-- Every finite-rank noncyclic free group maps onto the integral wreath product. -/
theorem freeWreathMap_surjective {r : ℕ} (hr : 2 ≤ r) :
    Function.Surjective (freeWreathMap r) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← wreath_closure_generators]
  apply (Subgroup.closure_le _).mpr
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · refine ⟨FreeGroup.of ⟨0, by omega⟩, ?_⟩
    simp [freeWreathMap, freeWreathGenerator]
  · have hg' : g = wreathLamp := Set.mem_singleton_iff.mp hg
    subst g
    refine ⟨FreeGroup.of ⟨1, by omega⟩, ?_⟩
    simp [freeWreathMap, freeWreathGenerator]

/-- The induced map from a finite-rank free metabelian group to the wreath product. -/
def metabelianWreathMap (r : ℕ) : FreeMetabelian (Fin r) →* IntegralWreath :=
  freeMetabelianLift (freeWreathMap r) wreath_derivedSeries_two_eq_bot

/-- Every finite-rank noncyclic free metabelian group maps onto the integral wreath product. -/
theorem metabelianWreathMap_surjective {r : ℕ} (hr : 2 ≤ r) :
    Function.Surjective (metabelianWreathMap r) := by
  exact freeMetabelianLift_surjective _ _ (freeWreathMap_surjective hr)

end
end HZFormalization


