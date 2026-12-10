import HZFormalization.FolnerCyclic
import HZFormalization.FolnerExtensions
import Mathlib.GroupTheory.Solvable

/-! # Solvable groups have finite Følner sets -/

namespace HZFormalization

open scoped Pointwise nonZeroDivisors

noncomputable section

universe u

section Local

variable {G H : Type*} [Group G] [Group H] [DecidableEq G] [DecidableEq H]

private theorem card_boundary_image (f : G →* H) (hf : Function.Injective f)
    (a : G) (S : Finset G) :
    ((({f a} : Finset H) * S.image f) \ S.image f).card = ((({a} : Finset G) * S) \ S).card := by
  have h : ((({a} : Finset G) * S) \ S).image f =
      (({f a} : Finset H) * S.image f) \ S.image f := by
    rw [Finset.image_sdiff _ _ hf, Finset.image_mul f, Finset.image_singleton]
  rw [← h, Finset.card_image_of_injective _ hf]

/-- It suffices to find a subgroup with the finite Følner property containing each finite set. -/
theorem hasLeftFolnerSets_of_local_subgroups
    (h : ∀ T : Finset G, ∃ N : Subgroup G, (T : Set G) ⊆ N ∧ HasLeftFolnerSets N) :
    HasLeftFolnerSets G := by
  intro T ε hε
  obtain ⟨N, hTN, hN⟩ := h T
  let U : Finset N := T.attach.image (fun a => ⟨a.val, hTN a.property⟩)
  obtain ⟨S, hS, hbound⟩ := hN U ε hε
  refine ⟨S.image N.subtype, hS.image _, fun g hg => ?_⟩
  let a : N := ⟨g, hTN hg⟩
  have haU : a ∈ U := Finset.mem_image.mpr ⟨⟨g, hg⟩, by simp, rfl⟩
  change (((({N.subtype a} : Finset G) * S.image N.subtype) \ S.image N.subtype).card : ℚ) <
    ε * ((S.image N.subtype).card : ℚ)
  rw [card_boundary_image N.subtype N.subtype_injective, Finset.card_image_of_injective _ N.subtype_injective]
  exact hbound a haU

end Local

section Abelian

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Adjoining one generator to an abelian subgroup gives a cyclic quotient. -/
private theorem closure_insert_quotient_cyclic (g : G) (T : Finset G) :
    let A := Subgroup.closure (T : Set G)
    let B := Subgroup.closure ((insert g T : Finset G) : Set G)
    IsCyclic (B ⧸ A.subgroupOf B) := by
  dsimp only
  let A := Subgroup.closure (T : Set G)
  let B := Subgroup.closure ((insert g T : Finset G) : Set G)
  let N := A.subgroupOf B
  let q := QuotientGroup.mk' N
  let b : B := ⟨g, Subgroup.subset_closure (Finset.mem_insert_self g T)⟩
  let P := (Subgroup.zpowers (q b)).comap q
  have hBP : B ≤ P.map B.subtype := by
    apply (Subgroup.closure_le (P.map B.subtype)).mpr
    intro x hx
    let y : B := ⟨x, Subgroup.subset_closure hx⟩
    refine ⟨y, ?_, rfl⟩
    change q y ∈ Subgroup.zpowers (q b)
    rcases Finset.mem_insert.mp hx with hxg | hxT
    · rw [show y = b from Subtype.ext hxg]
      exact Subgroup.mem_zpowers _
    · have hy : y ∈ N := Subgroup.subset_closure hxT
      rw [show q y = 1 from (QuotientGroup.eq_one_iff y).mpr hy]
      exact Subgroup.one_mem _
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨q b, top_unique (fun z _ => ?_)⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
  obtain ⟨y', hy', he⟩ := hBP y.property
  exact (Subtype.ext he : y' = y) ▸ hy'

/-- A finitely generated subgroup of an abelian group has finite Følner sets. -/
theorem hasLeftFolnerSets_closure_finset (T : Finset G) :
    HasLeftFolnerSets (Subgroup.closure (T : Set G)) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Subgroup.closure_empty]
    exact hasLeftFolnerSets_of_finite
  | @insert g T hg ih =>
    let A := Subgroup.closure (T : Set G)
    let B := Subgroup.closure ((insert g T : Finset G) : Set G)
    have hAB : A ≤ B := Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    let N := A.subgroupOf B
    letI : DecidableEq (B ⧸ N) := Classical.decEq _
    letI : IsCyclic (B ⧸ N) := closure_insert_quotient_cyclic g T
    change HasLeftFolnerSets B
    exact hasLeftFolnerSets_of_normal N (ih.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hAB).symm)
      hasLeftFolnerSets_of_isCyclic

/-- Every abelian group has finite Følner sets. -/
theorem hasLeftFolnerSets_of_commGroup : HasLeftFolnerSets G :=
  hasLeftFolnerSets_of_local_subgroups fun T => ⟨Subgroup.closure (T : Set G),
    Subgroup.subset_closure, hasLeftFolnerSets_closure_finset T⟩

end Abelian

private theorem map_derivedSeries_commutator (G : Type u) [Group G] (n : ℕ) :
    (derivedSeries (commutator G) n).map (commutator G).subtype = derivedSeries G (n + 1) := by
  induction n with
  | zero => rw [derivedSeries_zero, derivedSeries_one, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ n ih =>
    rw [derivedSeries_succ (commutator G) n, Subgroup.map_commutator, ih, derivedSeries_succ G (n + 1)]

private theorem hasLeftFolnerSets_of_derivedSeries_eq_bot (n : ℕ) :
    ∀ {G : Type u} [Group G] [DecidableEq G], derivedSeries G n = ⊥ → HasLeftFolnerSets G := by
  induction n with
  | zero =>
    intro G _ _ hn
    rw [derivedSeries_zero] at hn
    letI : Subsingleton G := ⟨fun x y => by
      have hx : x ∈ (⊥ : Subgroup G) := hn ▸ Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup G) := hn ▸ Subgroup.mem_top y
      exact (Subgroup.mem_bot.mp hx).trans (Subgroup.mem_bot.mp hy).symm⟩
    exact hasLeftFolnerSets_of_finite
  | succ n ih =>
    intro G _ _ hn
    have hd : derivedSeries (commutator G) n = ⊥ := by
      apply Subgroup.map_injective (commutator G).subtype_injective
      rwa [Subgroup.map_bot, map_derivedSeries_commutator]
    letI hdec : DecidableEq (G ⧸ commutator G) := Classical.decEq _
    letI : DecidableEq (Abelianization G) := hdec
    exact hasLeftFolnerSets_of_normal (commutator G) (ih hd)
      (hasLeftFolnerSets_of_commGroup (G := Abelianization G))

/-- Every solvable group has the finite Følner property used in (F2). -/
theorem hasLeftFolnerSets_of_isSolvable (G : Type u) [Group G] [DecidableEq G] [IsSolvable G] :
    HasLeftFolnerSets G := by
  obtain ⟨n, hn⟩ := IsSolvable.solvable (G := G)
  exact hasLeftFolnerSets_of_derivedSeries_eq_bot n hn

/-- Cartesian powers of a solvable group are solvable with the same derived-length bound. -/
theorem isSolvable_fun_of_isSolvable (I G : Type*) [Group G] [IsSolvable G] : IsSolvable (I → G) := by
  obtain ⟨n, hn⟩ := IsSolvable.solvable (G := G)
  refine ⟨⟨n, le_bot_iff.mp ?_⟩⟩
  intro f hf
  apply Subgroup.mem_bot.mpr
  funext i
  let p : (I → G) →* G :=
    { toFun := fun x => x i
      map_one' := rfl
      map_mul' _ _ := rfl }
  have h := map_derivedSeries_le_derivedSeries (f := p) n (Subgroup.mem_map_of_mem p hf)
  rw [hn] at h
  exact Subgroup.mem_bot.mp h

/-- The Ore conclusion of (F2) for the ordered solvable groups used in the paper. -/
@[implicit_reducible]
def groupAlgebraOreSet_of_ordered_solvable (G : Type u) [Group G] [LinearOrder G]
    [MulLeftStrictMono G] [IsSolvable G] : OreLocalization.OreSet (MonoidAlgebra ℚ G)⁰ :=
  groupAlgebraOreSet_of_folner (hasLeftFolnerSets_of_isSolvable G)

/-- The right Ore conclusion for the same ordered solvable groups. -/
@[implicit_reducible]
def groupAlgebraOppositeOreSet_of_ordered_solvable (G : Type u) [Group G] [LinearOrder G]
    [MulLeftStrictMono G] [IsSolvable G] : OreLocalization.OreSet ((MonoidAlgebra ℚ G)ᵐᵒᵖ)⁰ :=
  groupAlgebraOppositeOreSet_of_small_products (hasLeftFolnerSets_of_isSolvable G).hasSmallLeftProducts

/-- Group algebras of Cartesian powers satisfy both Ore conditions. The unique-product
hypothesis follows from a left order and supplies the domain hypothesis on every power. -/
theorem groupAlgebra_twoSidedOre_of_solvable_power (I G : Type*) [Group G]
    [UniqueProds G] [IsSolvable G] :
    Nonempty (OreLocalization.OreSet (MonoidAlgebra ℚ (I → G))⁰) ∧
      Nonempty (OreLocalization.OreSet ((MonoidAlgebra ℚ (I → G))ᵐᵒᵖ)⁰) := by
  letI : IsSolvable (I → G) := isSolvable_fun_of_isSolvable I G
  letI : DecidableEq (I → G) := Classical.decEq _
  have h := (hasLeftFolnerSets_of_isSolvable (I → G)).hasSmallLeftProducts
  exact ⟨⟨groupAlgebraOreSet_of_small_products h⟩, ⟨groupAlgebraOppositeOreSet_of_small_products h⟩⟩

end
end HZFormalization
