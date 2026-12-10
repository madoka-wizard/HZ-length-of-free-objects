import HZFormalization.OrderedCoordinateFractions
import HZFormalization.InsertionSubsets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Nonvanishing of the Ore fraction shuffle product -/

namespace HZFormalization

open scoped BigOperators

noncomputable section

/-- The increasing enumeration of the inserted coordinates. -/
def insertionSubsetInclude {n d : ℕ} (s : InsertionSubset n d) : Fin d ↪ Fin (n + d) :=
  (s.val.orderEmbOfFin s.property).toEmbedding

theorem insertionSubsetInclude_strictMono {n d : ℕ} (s : InsertionSubset n d) :
    StrictMono (insertionSubsetInclude s) := (s.val.orderEmbOfFin s.property).strictMono

theorem insertionSubsetComplement_strictMono {n d : ℕ} (s : InsertionSubset n d) :
    StrictMono (insertionSubsetComplement s) := (s.valᶜ.orderEmbOfFin _).strictMono

theorem insertionSubset_nonempty (n d : ℕ) : Nonempty (InsertionSubset n d) :=
  ⟨⟨Finset.univ.map (Fin.natAddEmb n), by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩⟩

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G]

/-- The finite sum over complementary ordered coordinate embeddings. -/
def coordinateFractionShuffle {n d : ℕ} (x : GroupPowerFraction G (Fin d))
    (y : GroupPowerFraction G (Fin n)) : GroupPowerFraction G (Fin (n + d)) :=
  ∑ s : InsertionSubset n d, groupPowerFractionMap G (insertionSubsetInclude s) x *
    groupPowerFractionMap G (insertionSubsetComplement s) y

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

local instance (k : ℕ) : LinearOrder (GroupPowerFraction G (Fin k)) := groupPowerFractionOrder G (Fin k)
local instance (k : ℕ) : IsStrictOrderedRing (GroupPowerFraction G (Fin k)) :=
  groupPowerFractionOrder_isStrictOrderedRing

/-- Every nonempty partial sum of shuffle summands has the same strict sign. -/
theorem coordinateFractionShuffle_partial_ne_zero {n d : ℕ} {x : GroupPowerFraction G (Fin d)}
    {y : GroupPowerFraction G (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    (t : Finset (InsertionSubset n d)) (ht : t.Nonempty) :
    (∑ s ∈ t, groupPowerFractionMap G (insertionSubsetInclude s) x *
      groupPowerFractionMap G (insertionSubsetComplement s) y) ≠ 0 := by
  let a (s : InsertionSubset n d) := groupPowerFractionMap G (insertionSubsetInclude s)
  let b (s : InsertionSubset n d) := groupPowerFractionMap G (insertionSubsetComplement s)
  have ha (s : InsertionSubset n d) := groupPowerFractionMap_strictMono (G := G)
    (insertionSubsetInclude s) (insertionSubsetInclude_strictMono s)
  have hb (s : InsertionSubset n d) := groupPowerFractionMap_strictMono (G := G)
    (insertionSubsetComplement s) (insertionSubsetComplement_strictMono s)
  have apos (h : 0 < x) (s : InsertionSubset n d) : 0 < a s x := by
    simpa only [a, map_zero] using ha s h
  have aneg (h : x < 0) (s : InsertionSubset n d) : a s x < 0 := by
    simpa only [a, map_zero] using ha s h
  have bpos (h : 0 < y) (s : InsertionSubset n d) : 0 < b s y := by
    simpa only [b, map_zero] using hb s h
  have bneg (h : y < 0) (s : InsertionSubset n d) : b s y < 0 := by
    simpa only [b, map_zero] using hb s h
  change (∑ s ∈ t, a s x * b s y) ≠ 0
  have pos (h : ∀ s : InsertionSubset n d, 0 < a s x * b s y) :
      0 < ∑ s ∈ t, a s x * b s y :=
    Finset.sum_pos (fun s _ => h s) ht
  have neg (h : ∀ s : InsertionSubset n d, a s x * b s y < 0) :
      (∑ s ∈ t, a s x * b s y) < 0 := by
    apply neg_pos.mp
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun s _ => neg_pos.mpr (h s)) ht
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · exact (pos fun s => mul_pos_of_neg_of_neg (aneg hx s) (bneg hy s)).ne'
  · exact (neg fun s => mul_neg_of_neg_of_pos (aneg hx s) (bpos hy s)).ne
  · exact (neg fun s => mul_neg_of_pos_of_neg (apos hx s) (bneg hy s)).ne
  · exact (pos fun s => mul_pos (apos hx s) (bpos hy s)).ne'

/-- The shuffle summands all have the same strict sign, so their sum is nonzero. -/
theorem coordinateFractionShuffle_ne_zero {n d : ℕ} {x : GroupPowerFraction G (Fin d)}
    {y : GroupPowerFraction G (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    coordinateFractionShuffle G x y ≠ 0 := by
  letI := insertionSubset_nonempty n d
  exact coordinateFractionShuffle_partial_ne_zero G hx hy Finset.univ Finset.univ_nonempty

end
end HZFormalization
