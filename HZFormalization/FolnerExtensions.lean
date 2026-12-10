import HZFormalization.GroupAlgebraFolnerOre
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-! # Finite Følner sets in group extensions -/

namespace HZFormalization

open scoped Pointwise

noncomputable section

variable {G Q : Type*} [Group G] [Group Q] [DecidableEq G] [DecidableEq Q]

/-- Counting the source points that leave a finite set is the same as counting its left boundary. -/
theorem card_leftExit_eq_boundary (g : G) (S : Finset G) :
    (S.filter (fun s => g * s ∉ S)).card = ((({g} : Finset G) * S) \ S).card := by
  have h : (S.filter (fun s => g * s ∉ S)).image (fun s => g * s) =
      (({g} : Finset G) * S) \ S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hsS, hsOut⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_sdiff.mpr ⟨Finset.mul_mem_mul (Finset.mem_singleton_self g) hsS, hsOut⟩
    · intro hx
      obtain ⟨hm, hnot⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨g', hg', s, hs, rfl⟩ := Finset.mem_mul.mp hm
      obtain rfl := Finset.mem_singleton.mp hg'
      exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hnot⟩, rfl⟩
  rw [← h, Finset.card_image_of_injective _ (mul_right_injective g)]

variable (p : G →* Q) (l : Q → G) (hl : Function.RightInverse l p)

private def folnerFibrePoint : Q × p.ker ↪ G where
  toFun qn := l qn.1 * (qn.2 : G)
  inj' := by
    rintro ⟨q, a⟩ ⟨r, b⟩ h
    have hq : q = r := by
      have hp := congrArg p h
      change p (l q * (a : G)) = p (l r * (b : G)) at hp
      simpa only [map_mul, hl q, hl r, MonoidHom.mem_ker.mp a.property,
        MonoidHom.mem_ker.mp b.property, mul_one] using hp
    subst r
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))

private def folnerFibreCorrection (g : G) (q : Q) : p.ker :=
  ⟨(l (p g * q))⁻¹ * g * l q, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hl, hl, mul_assoc, inv_mul_cancel]⟩

omit [DecidableEq G] [DecidableEq Q] in
private theorem folnerFibrePoint_translate (g : G) (q : Q) (n : p.ker) :
    folnerFibrePoint p l hl (p g * q, folnerFibreCorrection p l hl g q * n) =
      g * folnerFibrePoint p l hl (q, n) := by
  change l (p g * q) * (((l (p g * q))⁻¹ * g * l q) * (n : G)) = g * (l q * (n : G))
  group

private theorem card_folnerRectangle_boundary_le (g : G) (U : Finset Q) (V : Finset p.ker) :
    ((({g} : Finset G) * (U.product V).map (folnerFibrePoint p l hl)) \
      (U.product V).map (folnerFibrePoint p l hl)).card ≤
      ((({p g} : Finset Q) * U) \ U).card * V.card +
        ∑ q ∈ U, ((({folnerFibreCorrection p l hl g q} : Finset p.ker) * V) \ V).card := by
  let A := (U.product V).map (folnerFibrePoint p l hl)
  let outQ := U.filter (fun q => p g * q ∉ U)
  let outN (q : Q) := V.filter (fun n => folnerFibreCorrection p l hl g q * n ∉ V)
  let B := outQ.product V ∪ U.biUnion (fun q => ({q} : Finset Q).product (outN q))
  let e := (folnerFibrePoint p l hl).trans (Equiv.mulLeft g).toEmbedding
  have hsub : (({g} : Finset G) * A) \ A ⊆ B.map e := by
    intro x hx
    obtain ⟨hx, hxA⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨g', hg', y, hy, rfl⟩ := Finset.mem_mul.mp hx
    have hgg : g' = g := Finset.mem_singleton.mp hg'
    subst g'
    obtain ⟨⟨q, n⟩, hqn, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hq, hn⟩ := Finset.mem_product.mp hqn
    refine Finset.mem_map.mpr ⟨(q, n), ?_, rfl⟩
    by_cases hq' : p g * q ∈ U
    · have hn' : folnerFibreCorrection p l hl g q * n ∉ V := by
        intro hn'
        apply hxA
        exact Finset.mem_map.mpr ⟨_, Finset.mem_product.mpr ⟨hq', hn'⟩,
          folnerFibrePoint_translate p l hl g q n⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨q, hq,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self q, Finset.mem_filter.mpr ⟨hn, hn'⟩⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq, hq'⟩, hn⟩))
  have hB : ((({g} : Finset G) * A) \ A).card ≤ B.card := by
    simpa only [Finset.card_map] using Finset.card_le_card hsub
  have hunion : B.card ≤ (outQ.product V).card + (U.biUnion fun q => ({q} : Finset Q).product (outN q)).card :=
    Finset.card_union_le _ _
  have hsum : (U.biUnion fun q => ({q} : Finset Q).product (outN q)).card ≤ ∑ q ∈ U, (outN q).card := by
    simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton, one_mul] using
      (Finset.card_biUnion_le (s := U) (t := fun q => ({q} : Finset Q).product (outN q)))
  calc
    _ ≤ B.card := hB
    _ ≤ (outQ.product V).card + (U.biUnion fun q => ({q} : Finset Q).product (outN q)).card := hunion
    _ ≤ outQ.card * V.card + ∑ q ∈ U, (outN q).card := by
      rw [Finset.product_eq_sprod, Finset.card_product]
      exact Nat.add_le_add_left hsum _
    _ = _ := by simp only [outQ, outN, card_leftExit_eq_boundary]

/-- The finite Følner property is closed under group extensions. -/
theorem hasLeftFolnerSets_of_extension (p : G →* Q) (hp : Function.Surjective p)
    (hN : HasLeftFolnerSets p.ker) (hQ : HasLeftFolnerSets Q) : HasLeftFolnerSets G := by
  intro T ε hε
  let η : ℚ := ε / 2
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨l, hl⟩ := hp.hasRightInverse
  obtain ⟨U, hU, hQbound⟩ := hQ (T.image p) η hη
  let C := (T.product U).image (fun gq => folnerFibreCorrection p l hl gq.1 gq.2)
  obtain ⟨V, hV, hNbound⟩ := hN C η hη
  let A := (U.product V).map (folnerFibrePoint p l hl)
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hU
    obtain ⟨n, hn⟩ := hV
    exact ⟨_, Finset.mem_map.mpr ⟨(q, n), Finset.mem_product.mpr ⟨hq, hn⟩, rfl⟩⟩
  intro g hg
  let Uout := (({p g} : Finset Q) * U) \ U
  let Vout (q : Q) := (({folnerFibreCorrection p l hl g q} : Finset p.ker) * V) \ V
  have h1 : (Uout.card : ℚ) < η * (U.card : ℚ) :=
    hQbound (p g) (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
  have h2 (q : Q) (hq : q ∈ U) : ((Vout q).card : ℚ) ≤ η * (V.card : ℚ) :=
    (hNbound _ (Finset.mem_image.mpr ⟨(g, q), Finset.mem_product.mpr ⟨hg, hq⟩, rfl⟩)).le
  have hVpos : 0 < (V.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hV
  have hsum : (∑ q ∈ U, ((Vout q).card : ℚ)) ≤ (U.card : ℚ) * (η * (V.card : ℚ)) := by
    calc
      _ ≤ ∑ _q ∈ U, η * (V.card : ℚ) := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_folnerRectangle_boundary_le p l hl g U V
  change ((({g} : Finset G) * A) \ A).card ≤ Uout.card * V.card + ∑ q ∈ U, (Vout q).card at hcard
  calc
    _ ≤ (Uout.card : ℚ) * (V.card : ℚ) + ∑ q ∈ U, ((Vout q).card : ℚ) := by exact_mod_cast hcard
    _ < η * (U.card : ℚ) * (V.card : ℚ) + (U.card : ℚ) * (η * (V.card : ℚ)) :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right h1 hVpos) hsum
    _ = ε * (A.card : ℚ) := by
      simp only [A, Finset.card_map, Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul, η]
      ring

/-- The extension criterion in the normal-subgroup and quotient formulation. -/
theorem hasLeftFolnerSets_of_normal (N : Subgroup G) [N.Normal] [DecidableEq (G ⧸ N)]
    (hN : HasLeftFolnerSets N) (hQ : HasLeftFolnerSets (G ⧸ N)) : HasLeftFolnerSets G := by
  refine hasLeftFolnerSets_of_extension (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) ?_ hQ
  rwa [QuotientGroup.ker_mk']

end
end HZFormalization
