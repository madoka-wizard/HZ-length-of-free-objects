import HZFormalization.DistinguishedCoordinateUnits
import HZFormalization.DistinguishedCoordinateFiniteSum
import HZFormalization.InsertionShuffles

/-! # Nonvanishing of the double shuffle sum in Lemma 6.12 -/

namespace HZFormalization

open scoped BigOperators

noncomputable section

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G]
  [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

local notation "D" n => GroupPowerFraction G (Fin n)
local notation "F" n => GroupPowerFraction G (Option (Fin n))
local notation "term[" n "]" => distinguishedCoordinateTerm G (Fin n)

attribute [local instance] groupPowerOreSet

/-- The shuffle sum with a distinguished coordinate present in the second factor. -/
def insertionDistinguishedShuffle {n d : ℕ} (x : D d) (y : F n) : F (n + d) :=
  ∑ s : InsertionSubset n d,
    groupPowerFractionMap G (positiveCoordinateEmbedding (insertionSubsetInclude s)) x *
    groupPowerFractionMap G (distinguishedCoordinateEmbedding (insertionSubsetComplement s)) y

/-- The first distinguished coefficient of a shuffle is the shuffle of the first coefficient. -/
theorem insertionDistinguishedShuffle_firstTerm {n d : ℕ} {x : D d} {y : F n}
    (hx : x ≠ 0) {g : G} {a : (D n)ˣ} (hy : term[n] y = ((g, a) : G × (D n)ˣ)) :
    ∃ b : (D (n + d))ˣ, (b : D (n + d)) = coordinateFractionShuffle G x (a : D n) ∧
      term[n + d] (insertionDistinguishedShuffle G x y) = ((g, b) : G × (D (n + d))ˣ) := by
  letI := insertionSubset_nonempty n d
  let f (s : InsertionSubset n d) : F (n + d) :=
    groupPowerFractionMap G (positiveCoordinateEmbedding (insertionSubsetInclude s)) x *
    groupPowerFractionMap G (distinguishedCoordinateEmbedding (insertionSubsetComplement s)) y
  let b (s : InsertionSubset n d) : (D (n + d))ˣ :=
    Units.mk0 _ ((map_ne_zero (groupPowerFractionMap G (insertionSubsetInclude s))).mpr hx) *
      Units.map (groupPowerFractionMap G (insertionSubsetComplement s)).toMonoidHom a
  have hterm (s : InsertionSubset n d) : term[n + d] (f s) = ((g, b s) : G × (D (n + d))ˣ) := by
    dsimp only [f]
    rw [map_mul, distinguishedCoordinateTerm_positive G _ hx,
      distinguishedCoordinateTerm_map G, hy, firstTermMap_coe, ← WithZero.coe_mul]
    exact congrArg (fun u : G × (D (n + d))ˣ => (u : WithZero (G × (D (n + d))ˣ)))
      (Prod.ext (one_mul _) rfl)
  exact distinguishedCoordinateTerm_sum_same G (Fin (n + d)) Finset.univ f b g Finset.univ_nonempty
    (fun s _ => hterm s) (fun t _ ht => coordinateFractionShuffle_partial_ne_zero G hx a.ne_zero t ht)

/-- A diagonal group unit including the distinguished coordinate. -/
def diagonalInsertionFraction (n : ℕ) (g : G) : F n :=
  (groupAlgebraOreUnit (Option (Fin n) → G) (fun _ => g)).val

/-- Formula (6.7) is nonzero whenever its family of symbols and input coefficient are nonzero. -/
theorem insertionDistinguishedShuffle_sum_ne_zero {n d : ℕ} (x : G →₀ D d) (hx : x ≠ 0)
    (y : F n) (hy : y ≠ 0) :
    (∑ g ∈ x.support, insertionDistinguishedShuffle G (x g) (diagonalInsertionFraction G n g * y)) ≠ 0 := by
  classical
  let p := WithZero.unzero (distinguishedCoordinateTerm_ne_zero G (Fin n) hy)
  have hp : term[n] y = (p : WithZero (G × (D n)ˣ)) :=
    (WithZero.coe_unzero (distinguishedCoordinateTerm_ne_zero G (Fin n) hy)).symm
  let f (g : G) := insertionDistinguishedShuffle G (x g) (diagonalInsertionFraction G n g * y)
  have hterm (g : G) (hg : g ∈ x.support) :
      ∃ b : (D (n + d))ˣ, term[n + d] (f g) = ((g * p.1, b) : G × (D (n + d))ˣ) := by
    have hd : term[n] (diagonalInsertionFraction G n g * y) =
        ((g * p.1, groupAlgebraOreUnit (Fin n → G) (fun _ => g) * p.2) : G × (D n)ˣ) := by
      rw [map_mul, diagonalInsertionFraction, distinguishedCoordinateTerm_unit G, hp, ← WithZero.coe_mul]
      rfl
    obtain ⟨b, _, hb⟩ := insertionDistinguishedShuffle_firstTerm G (Finsupp.mem_support_iff.mp hg) hd
    exact ⟨b, hb⟩
  let g₀ := x.support.min' (Finsupp.support_nonempty_iff.mpr hx)
  have hg₀ : g₀ ∈ x.support := Finset.min'_mem _ _
  obtain ⟨b, hb⟩ := hterm g₀ hg₀
  have hsum := distinguishedCoordinateTerm_sum_unique_min G (Fin (n + d)) x.support f g₀ hg₀ _ _ hb
    (fun g hg hne => by
      obtain ⟨c, hc⟩ := hterm g hg
      have hlt : g₀ < g := lt_of_le_of_ne (Finset.min'_le _ _ hg) hne.symm
      exact ⟨g * p.1, c, mul_lt_mul_left hlt p.1, hc⟩)
  change (∑ g ∈ x.support, f g) ≠ 0
  intro hzero
  rw [hzero, map_zero] at hsum
  exact WithZero.coe_ne_zero hsum.symm

end
end HZFormalization
