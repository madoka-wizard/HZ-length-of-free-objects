import HZFormalization.InsertionDegreeZeroLifting
import HZFormalization.InsertionDetectionSeparation
import HZFormalization.InsertionPairTruncation

/-! # Lifting the previous residual detection through degree zero -/

namespace HZFormalization

open scoped Ordinal

noncomputable section

set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule successorIntersectionModule

variable (C : OreTowerStage.{0})

local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor
local notation "M" => InsertionModule C ℚ
local notation "F" => insertionSuccessorFiltration C ℚ
local notation "P" n => (insertionTruncationNumerator C ℚ n ⊓ insertionTruncationKernel C ℚ n :
  Submodule T (M ⧸ F (n + 1)))

/-- The lift from the two-coordinate target retains the prescribed degree-zero lamp and
the prescribed successor base coordinate. -/
theorem exists_insertionLift_of_oreDetectionPair {A G E : Type} [Group A] [Group G] [Group E]
    {aToC : A →* C.carrier} {η : G →* E} {ζ : G →* A} (δ : Ordinal.{v})
    (hprev : OreTowerVectorLiftProperty C aToC η ζ δ)
    (hproj : ∀ n, Module.Projective S (P (n + 1)))
    (hcount : ∀ n, CountablyGeneratedModule S (P (n + 1)))
    (ρ : E →* OreDetectionPairGroup C) (hζ : IsZetaMap η ζ (SemidirectProduct.inr.comp aToC) ρ)
    (α : Ordinal.{v}) (hα : α ≠ 0) (hd : HasLowerCentralDepth ρ α) :
    ∃ ρ' : E →* InsertionDetectionGroup C,
      IsZetaMap η ζ (SemidirectProduct.inr.comp (C.successorInclusion.comp aToC)) ρ' ∧
      HasLowerCentralDepth ρ' (α + δ * Ordinal.omega0) ∧
      ∀ x : E, (ρ' x).left.toAdd 0 = insertionScalarDegreeZeroOfFraction C (ρ x).left.toAdd.1 ∧
        (ρ' x).right = ⟨Multiplicative.ofAdd (ρ x).left.toAdd.2, (ρ x).right⟩ := by
  let D := oreSplitDatum C.successor (C.successorInclusion.comp aToC) M
  let j : M →ₗ[T] M := 0
  let p := oreDetectionPairToInsertionTruncation C aToC
  have hj : ∀ n (hn : 0 < n), j.range ≤ insertionSuccessorPartialProduct C ℚ n hn := by
    intro n hn
    change (0 : M →ₗ[T] M).range ≤ _
    rw [LinearMap.range_zero]
    exact bot_le
  obtain ⟨l, hζl, hl, hdl⟩ := exists_zetaLift_insertionFromGradeZero C ℚ δ hprev D j hj hproj hcount
    (p.comp ρ) (hζ.postcomp p (oreDetectionPairToInsertionTruncation_comp_sigma C aToC)) α hα (hd.postcomp p)
  let e : D.Extension j ≃* InsertionDetectionGroup C :=
    oreSplitDatumExtensionEquiv C.successor (C.successorInclusion.comp aToC) j
  refine ⟨e.toMonoidHom.comp l, hζl.postcomp e.toMonoidHom ?_, hdl.postcomp _, ?_⟩
  · exact oreSplitDatumExtensionEquiv_comp_sigma C.successor (C.successorInclusion.comp aToC) j
  · intro x
    have hx := DFunLike.congr_fun hl x
    have hc := congrArg (fun y : D.Extension ((F 1).mkQ.comp j) =>
      insertionTruncationCoordinate C ℚ 0 y.coefficient) hx
    change insertionTruncationCoordinate C ℚ 0 ((F 1).mkQ (l x).coefficient) =
      insertionTruncationCoordinate C ℚ 0 (insertionPairTruncationLamp C (ρ x).left.toAdd.1) at hc
    rw [insertionTruncationCoordinate_mkQ, insertionPairTruncationLamp_coord] at hc
    exact ⟨hc, congrArg (fun y : D.Extension ((F 1).mkQ.comp j) => y.base) hx⟩

variable {G E K : Type} [Group G] [Group E] [Group K]
  {η : G →* E} {ζ : G →* Multiplicative ℤ} {f : K →* E}

/-- Step 1 of Lemma 6.22, with the two original elements retained in the residual. -/
theorem exists_insertionLift_of_pairDetectionAlong (k : ℕ)
    (hprev : OreTowerVectorLiftProperty (rationalOreTower k) (rationalOreTowerCyclicInclusion k) η
      ζ ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0})))
    (hproj : ∀ n, Module.Projective (OreTowerGroupAlgebra (rationalOreTower k))
      (insertionTruncationNumerator (rationalOreTower k) ℚ (n + 1) ⊓
        insertionTruncationKernel (rationalOreTower k) ℚ (n + 1) :
        Submodule (OreTowerGroupAlgebra (rationalOreTower k).successor)
          (InsertionModule (rationalOreTower k) ℚ ⧸ insertionSuccessorFiltration (rationalOreTower k) ℚ (n + 2))))
    (hcount : ∀ n, CountablyGeneratedModule (OreTowerGroupAlgebra (rationalOreTower k))
      (insertionTruncationNumerator (rationalOreTower k) ℚ (n + 1) ⊓
        insertionTruncationKernel (rationalOreTower k) ℚ (n + 1) :
        Submodule (OreTowerGroupAlgebra (rationalOreTower k).successor)
          (InsertionModule (rationalOreTower k) ℚ ⧸ insertionSuccessorFiltration (rationalOreTower k) ℚ (n + 2))))
    (h : PairDetectionAlong η ζ f k) :
    ∃ ρ' : E →* InsertionDetectionGroup (rationalOreTower k),
      IsZetaMap η ζ
        (SemidirectProduct.inr.comp (rationalOreTowerCyclicInclusion (k + 1))) ρ' ∧
      HasLowerCentralDepth ρ' ((ω : Ordinal.{0}) ^ (↑(k + 2) : Ordinal.{0})) ∧
      ∃ (c d : iteratedResidual K (k + 1)) (m n : InsertionModule (rationalOreTower k) ℚ),
        m 0 ≠ 0 ∧ ρ' (f c) = ⟨Multiplicative.ofAdd m, 1⟩ ∧
        ρ' (f d) = ⟨Multiplicative.ofAdd n, SemidirectProduct.inl (Multiplicative.ofAdd 1)⟩ := by
  obtain ⟨ρ, hζ, hd, c, d, hc, hd', hρc, hρd⟩ := h
  let δ : Ordinal.{0} := ω ^ (↑(k + 1) : Ordinal.{0})
  have hδ : δ ≠ 0 := (Ordinal.opow_pos _ Ordinal.omega0_pos).ne'
  have hα : δ * 2 ≠ 0 := mul_ne_zero hδ (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0))
  obtain ⟨ρ', hζ', hdepth, hpres⟩ := exists_insertionLift_of_oreDetectionPair (rationalOreTower k)
    δ hprev hproj hcount ρ hζ (δ * 2) hα hd
  have ht : δ * 2 + δ * ω = (ω : Ordinal.{0}) ^ (↑(k + 2) : Ordinal.{0}) := by
    have htwo : (2 : Ordinal.{0}) + ω = ω := by simpa using Ordinal.natCast_add_omega0 2
    rw [← mul_add, htwo]
    change (ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0}) * ω = _
    rw [← Ordinal.opow_succ, ← Ordinal.natCast_succ (k + 1)]
  rw [ht] at hdepth
  refine ⟨ρ', hζ', hdepth, ⟨c, hc⟩, ⟨d, hd'⟩, (ρ' (f c)).left.toAdd, (ρ' (f d)).left.toAdd, ?_, ?_, ?_⟩
  · have hm : (ρ' (f c)).left.toAdd 0 = insertionScalarDegreeZeroOfFraction (rationalOreTower k) 1 := by
      simpa only [hρc] using (hpres (f c)).1
    intro hz
    exact one_ne_zero (insertionScalarDegreeZeroOfFraction_injective (rationalOreTower k)
      (hm.symm.trans (hz.trans (map_zero (insertionScalarDegreeZeroOfFraction (rationalOreTower k))).symm)))
  · exact SemidirectProduct.ext rfl (by simpa only [hρc] using (hpres (f c)).2)
  · exact SemidirectProduct.ext rfl (by simpa only [hρd] using (hpres (f d)).2)

end
end HZFormalization
