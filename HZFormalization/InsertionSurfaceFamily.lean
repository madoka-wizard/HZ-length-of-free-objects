import HZFormalization.GradedSeriesLeading
import HZFormalization.InsertionDegreeZeroInjection
import HZFormalization.InsertionDetectionSeparation
import HZFormalization.ResidualSurfaceCompletion
import HZFormalization.SolvableSemidirectRestriction
import HZFormalization.SurfaceAffineModule

/-! # Surface witnesses in the insertion semidirect product -/

namespace HZFormalization

open scoped Ordinal nonZeroDivisors

noncomputable section

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable (C : OreTowerStage.{0})

local notation "B" => C.successor.carrier
local notation "U" => InsertionModule C ℚ
local notation "D" => C.Fraction
local notation "T" => insertionOperator C ℚ (1 : D)
local notation "β" => groupAlgebraModuleMulAction B U
local notation "α" => divisionSuccessorAction C.fractionUnits

/-- Evaluate rational formal series at the insertion operator of the unit. -/
@[implicit_reducible]
def insertionSeriesModule : Module (PowerSeries ℚ) U :=
  GradedExponential.seriesModule (InsertionGrade C ℚ) T (insertionOperator_raises C ℚ 1)

attribute [local instance] insertionSeriesModule

private theorem insertionExpAction_rat (u : ℚ) (m : U) :
    insertionExpAction C ℚ (Multiplicative.ofAdd (algebraMap ℚ D u)) m =
      PowerSeries.rescale u (PowerSeries.exp ℚ) • m := by
  have hlin : insertionOperator C ℚ (algebraMap ℚ D u) = u • T := by
    change insertionLinearFamily C ℚ (algebraMap ℚ D u) = u • insertionLinearFamily C ℚ 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
  change GradedExponential.exp (InsertionGrade C ℚ) (insertionOperator C ℚ (algebraMap ℚ D u)) m =
    GradedExponential.series (InsertionGrade C ℚ) T (PowerSeries.rescale u (PowerSeries.exp ℚ)) m
  rw [hlin, GradedExponential.series_rescale_exp]

private theorem insertionAction_inl (p : Multiplicative D) (x : U) :
    (β (SemidirectProduct.inl (φ := α) p) (Multiplicative.ofAdd x)).toAdd =
      insertionExpAction C ℚ p x := by
  change insertionSuccessorRepresentation C ℚ (MonoidAlgebra.of ℚ B (SemidirectProduct.inl p)) x = _
  change (MonoidAlgebra.lift ℚ (Module.End ℚ U) B _) (MonoidAlgebra.of ℚ B (SemidirectProduct.inl p)) x = _
  rw [MonoidAlgebra.lift_of]
  change (↑((insertionExpAction C ℚ).toHomUnits p *
    (insertionDiagonalAction C ℚ).toHomUnits (1 : C.carrier)) : Module.End ℚ U) x = _
  rw [map_one, mul_one]
  rfl

/-- Formal series produce distinct lamps whenever the degree-zero component is nonzero. -/
theorem insertionSeries_smul_injective (m : U) (hm : m 0 ≠ 0) :
    Function.Injective fun F : PowerSeries ℚ => F • m := by
  refine GradedExponential.series_apply_injective_of_nonzero_leading (InsertionGrade C ℚ) T
    (insertionOperator_raises C ℚ 1) m (fun i hz => ?_)
  have hcoord (j : ℕ) (hj : j = i) : ((T ^ i) m) j = 0 := by
    subst j
    exact hz
  have hdeg : insertionGradeIterate C ℚ 0 1 i (m 0) = 0 :=
    (insertionOperator_pow_apply_add C ℚ 0 i 1 m).symm.trans (hcoord (0 + i) (Nat.zero_add i))
  exact hm ((insertionGradeIterate_zero_injective C ℚ i) (hdeg.trans (map_zero _).symm))

private def rationalInsertionAxis : Multiplicative ℚ →* Multiplicative D :=
  (algebraMap ℚ D).toAddMonoidHom.toMultiplicative

/-- The actual affine comparison for the restricted insertion action. -/
def insertionAffineMap (m n : U) :
    RationalSeriesGroup →* Multiplicative U ⋊[(β).comp (SemidirectProduct.inl (φ := α))] Multiplicative D :=
  (SemidirectProduct.map (MonoidHom.id _) (rationalInsertionAxis C) (by
    intro a
    apply MonoidHom.ext
    intro x
    apply Multiplicative.toAdd.injective
    change PowerSeries.rescale a.toAdd (PowerSeries.exp ℚ) • x.toAdd =
      (β (SemidirectProduct.inl (rationalInsertionAxis C a)) x).toAdd
    exact (insertionExpAction_rat C a.toAdd x.toAdd).symm.trans
      (insertionAction_inl C (rationalInsertionAxis C a) x.toAdd).symm)).comp (rationalSeriesAffineMap m n)

private theorem insertionAffineMap_lamp (m n : U) (F : PowerSeries ℚ) :
    insertionAffineMap C m n ⟨Multiplicative.ofAdd F, 1⟩ = ⟨Multiplicative.ofAdd (F • m), 1⟩ := by
  apply SemidirectProduct.ext
  · simp only [insertionAffineMap, MonoidHom.comp_apply, SemidirectProduct.map_left,
      rationalSeriesAffineMap_lamp, MonoidHom.id_apply]
  · simp only [insertionAffineMap, MonoidHom.comp_apply, SemidirectProduct.map_right,
      rationalSeriesAffineMap_lamp, map_one]

private theorem insertionAffineMap_shift (m n : U) :
    insertionAffineMap C m n ⟨1, Multiplicative.ofAdd (1 : ℚ)⟩ = ⟨Multiplicative.ofAdd n, Multiplicative.ofAdd (1 : D)⟩ := by
  apply SemidirectProduct.ext
  · simp only [insertionAffineMap, MonoidHom.comp_apply, SemidirectProduct.map_left,
      rationalSeriesAffineMap_shift, MonoidHom.id_apply]
  · apply Multiplicative.toAdd.injective
    simpa only [insertionAffineMap, MonoidHom.comp_apply, SemidirectProduct.map_right,
      rationalSeriesAffineMap_shift] using map_one (algebraMap ℚ D)

local notation "g" => SemidirectProduct.inl (φ := α) (Multiplicative.ofAdd (1 : D))

/-- Step 2 of Lemma 6.22, for the actual insertion module. -/
theorem exists_insertion_surface_family (ν : Completion SurfaceFreeGroup →* InsertionDetectionGroup C)
    (m n : U)
    (hx : ν (completionUnit SurfaceFreeGroup surfaceFreeX) = ⟨Multiplicative.ofAdd m, 1⟩)
    (hy : ν (completionUnit SurfaceFreeGroup surfaceFreeY) = ⟨Multiplicative.ofAdd n, g⟩) :
    ∃ S : Set (PowerSeries ℚ), ¬ S.Countable ∧ ∀ F ∈ S, ∃ r s : Completion SurfaceFreeGroup,
      inverseFirstCommutator r (completionUnit SurfaceFreeGroup surfaceFreeX) *
        inverseFirstCommutator s (completionUnit SurfaceFreeGroup surfaceFreeY) = 1 ∧
      ν r = ⟨Multiplicative.ofAdd (F • m), 1⟩ ∧ ν s = 1 := by
  let p : InsertionDetectionGroup C →* C.carrier :=
    SemidirectProduct.rightHom.comp SemidirectProduct.rightHom
  have hp : p.comp (ν.comp (completionUnit SurfaceFreeGroup)) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change p (ν (completionUnit SurfaceFreeGroup surfaceFreeY)) = 1
      rw [hy]
      rfl
    · change p (ν (completionUnit SurfaceFreeGroup surfaceFreeX)) = 1
      rw [hx]
      rfl
  have hab := completionUnit_abelianization_surjective SurfaceFreeGroup
  obtain ⟨l, hl, _⟩ := existsUnique_semidirect_restriction_of_solvable α β
    (completionUnit SurfaceFreeGroup) hab ν (fun x => DFunLike.congr_fun hp x)
  have hval (x : Completion SurfaceFreeGroup) : semidirectOverInl α β (l x) = ν x :=
    DFunLike.congr_fun hl x
  have hxl : l (completionUnit SurfaceFreeGroup surfaceFreeX) = ⟨Multiplicative.ofAdd m, 1⟩ := by
    apply semidirectOverInl_injective α β
    rw [hval, hx]
    exact SemidirectProduct.ext rfl (map_one SemidirectProduct.inl).symm
  have hyl : l (completionUnit SurfaceFreeGroup surfaceFreeY) =
      ⟨Multiplicative.ofAdd n, Multiplicative.ofAdd (1 : D)⟩ := by
    apply semidirectOverInl_injective α β
    rw [hval, hy]
    rfl
  let N (i : ℕ) := (insertionFiltration C ℚ i).toAddSubgroup.toSubgroup
  have hzero : N 0 = ⊤ := by
    ext x
    exact ⟨fun _ => Subgroup.mem_top x, fun _ i hi => (Nat.not_lt_zero i hi).elim⟩
  have hstep (i : ℕ) (a : Multiplicative D) (x : Multiplicative U) (hx : x ∈ N i) :
      ((β).comp (SemidirectProduct.inl (φ := α))) a x * x⁻¹ ∈ N (i + 1) := by
    change (β (SemidirectProduct.inl a) x).toAdd - x.toAdd ∈ insertionFiltration C ℚ (i + 1)
    have h : (β (SemidirectProduct.inl a) x).toAdd = insertionExpAction C ℚ a x.toAdd :=
      insertionAction_inl C a x.toAdd
    rw [h]
    exact insertionExpAction_sub_mem_filtration C ℚ a.toAdd hx
  have hsep (x : Multiplicative U) (hx : ∀ i, x ∈ N i) : x = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    exact hx (i + 1) i (Nat.lt_succ_self i)
  obtain ⟨S, hS, hw⟩ := exists_surface_family_in_filtered_semidirect _ N hzero hstep hsep hab l
    (insertionAffineMap C m n)
    (hxl.trans (by simpa only [one_smul] using (insertionAffineMap_lamp C m n 1).symm))
    (hyl.trans (insertionAffineMap_shift C m n).symm)
  refine ⟨S, hS, fun F hF => ?_⟩
  obtain ⟨r, s, hrel, hr, hs⟩ := hw F hF
  rw [insertionAffineMap_lamp] at hr
  refine ⟨r, s, hrel, ?_, ?_⟩
  · exact (hval r).symm.trans ((congrArg (semidirectOverInl α β) hr).trans
      (SemidirectProduct.ext rfl (map_one SemidirectProduct.inl)))
  · exact (hval s).symm.trans ((congrArg (semidirectOverInl α β) hs).trans
      (map_one (semidirectOverInl α β)))

/-- Steps 2–4 of Lemma 6.22. The lifted map and its two generator values are the
output of the insertion lifting step, and supply Proposition 6.20's exact input. -/
theorem nonempty_oreDetectionInput_of_insertion_lift {A G E K : Type} [Group A] [Group G] [Group E] [Group K]
    (aToC : A →* B) (η : G →* E) (ζ : G →* A) (sourceMap : K →* E) (hK : IsHZLocal K)
    (k : ℕ) (ρ : E →* InsertionDetectionGroup C)
    (hζ : IsZetaMap η ζ (SemidirectProduct.inr.comp aToC) ρ)
    (hdepth : HasLowerCentralDepth ρ ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0})))
    (c d : iteratedResidual K k) (m n : U) (hm : m 0 ≠ 0)
    (hc : ρ (sourceMap c) = ⟨Multiplicative.ofAdd m, 1⟩) (hd : ρ (sourceMap d) = ⟨Multiplicative.ofAdd n, g⟩) :
    Nonempty (OreDetectionInputAlong C.successor aToC η ζ sourceMap k g) := by
  have hkill : iteratedResidual K (k + 1) ≤ (ρ.comp sourceMap).ker := by
    intro x hx
    exact hdepth (lowerCentral_mem_map sourceMap ((iteratedResidual_bounds K (k + 1)).1 hx))
  obtain ⟨ν, hνx, hνy, hlift⟩ := exists_residual_surface_completion hK k (ρ.comp sourceMap) hkill c d
  obtain ⟨S, hS, hfamily⟩ := exists_insertion_surface_family C ν m n (hνx.trans hc) (hνy.trans hd)
  let f (F : PowerSeries ℚ) := F • m
  have hW : ¬ (f '' S).Countable := fun h =>
    hS (Set.countable_of_injective_of_countable_image (insertionSeries_smul_injective C m hm).injOn h)
  have hm' : m ≠ 0 := fun h => hm (congrFun h 0)
  apply nonempty_oreDetectionInput_of_insertionSurfaceFamily C aToC η ζ sourceMap k g ρ hζ hdepth c d m n hm' hc hd (f '' S) hW
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨r, s, hrel, hr, hs⟩ := hfamily F hF
  obtain ⟨r', s', hr', hs', hdefect⟩ := hlift r s hrel
  exact ⟨r', s', hr'.trans hr, hs'.trans hs, hdefect⟩

end
end HZFormalization
