import HZFormalization.BaseOreDetectionInput
import HZFormalization.CyclicSeriesProductFiltration
import HZFormalization.OreDetectionExterior
import HZFormalization.OreDetectionExteriorInvariance
import HZFormalization.CountableFieldSeparation
import HZFormalization.CompletionSurfaceLifts
import HZFormalization.OreDetectionCoefficients
import HZFormalization.FreeToWreath.Setup

/-! # Section 3.2: the initial pair

The completed surface relation is lifted in LF. Its rational-function detector
is defined on the completion of the wreath product, and then pulled back.
-/
namespace HZFormalization.FreeToWreath
open ExteriorSquareProduct
open scoped Ordinal nonZeroDivisors
noncomputable section
attribute [local instance] OreTowerStage.oreSet cyclicSeriesProductModule
structure BaseData where
  χ : LW →* BaseRationalGroup
  restriction : χ.comp ηW = SemidirectProduct.inr.comp SemidirectProduct.rightHom
  depth : lowerCentral LW Ordinal.omega0.{0} ≤ χ.ker
  p : LF
  r : LF
  s : LF
  lamp_p : χ (Lπ p) = ⟨Multiplicative.ofAdd (1 : RatFunc ℚ), 1⟩
  lamp_r : χ (Lπ r) = ⟨Multiplicative.ofAdd (RatFunc.X : RatFunc ℚ), 1⟩
  lamp_s : χ (Lπ s) = 1
  shift_a : χ (Lπ (ηF surfaceFreeY)) = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  defect : inverseFirstCommutator r p * inverseFirstCommutator s (ηF surfaceFreeY) ∈
    lowerCentral LF Ordinal.omega0.{0}


local instance : Algebra (RatFunc ℚ) RationalLaurentField := rationalExponentialAlgebra

/-- Section 3.2: choose the two independent completed lamp values and lift the relation in LF. -/
theorem base_data : Nonempty BaseData := by
  let f := epimorphism
  let a := surfaceFreeY
  let b := surfaceFreeX
  have ha : f a = wreathShift := epimorphism_y
  have hb : f b = wreathLamp := epimorphism_x
  let π := surfaceSeriesMap f 1 1
  have haπ : π (completionUnit F a) = ⟨1, Multiplicative.ofAdd (1 : ℚ)⟩ := by
    simp only [π, surfaceSeriesMap_unit, ha, wreathToRationalSeries_shift]
  obtain ⟨S, hS, hw⟩ := exists_uniform_base_surface_family_in_completion
    (completionUnit_abelianization_surjective SurfaceFreeGroup) π (completionUnit F a) haπ
  obtain ⟨T, hT, hTlift⟩ := exists_uncountable_base_lamps f b a hb ha
  let ι := rationalSeriesIntoLaurent
  have hi (A : Set (PowerSeries ℚ)) (hA : ¬ A.Countable) : ¬ (ι '' A).Countable :=
    fun h => hA ((h.preimage rationalSeriesIntoLaurent_injective).mono (Set.subset_preimage_image _ _))
  letI : Countable (RatFunc ℚ) := countable_rational_functions
  obtain ⟨_, ⟨P, hPS, rfl⟩, _, ⟨F, hFT, rfl⟩, μ, hμ₁, hμF, hμFP⟩ :=
    exists_scalar_product_separation (K := RatFunc ℚ) (E := RationalLaurentField)
      (ι '' S) (ι '' T) (hi S hS) (hi T hT) 0 1 RatFunc.X
  obtain ⟨p, hp⟩ := hTlift F hFT
  obtain ⟨r, s, hrel, hr, hs⟩ := hw P hPS p F hp
  obtain ⟨p', r', s', hp', hr', hs', hdefect⟩ := hF.exists_lifted_surface_witnesses a p r s hrel
  let d := baseRationalDetection (MonoidHom.id IntegralWreath) μ
  let χ := d.comp hW.toCompletion
  have hχ (x : LF) : χ (Lπ x) = d (completionMap f (hF.toCompletion x)) :=
    congrArg d (DFunLike.congr_fun toCompletion_square x)
  have hrestrict (x : IntegralWreath) : χ (ηW x) = SemidirectProduct.inr x.right := by
    have hx := DFunLike.congr_fun hW.toCompletion_comp x
    change hW.toCompletion (ηW x) = completionUnit IntegralWreath x at hx
    exact (congrArg d hx).trans (baseRationalDetection_unit (MonoidHom.id _) μ hμ₁ x)
  have hval (x : Completion SurfaceFreeGroup) (A : PowerSeries ℚ) (hx : π x = ⟨Multiplicative.ofAdd A, 1⟩) :
      d (completionMap f x) = ⟨Multiplicative.ofAdd (μ (ι A)), 1⟩ := by
    apply baseRationalDetection_apply_of_series
    simpa only [surfaceSeriesMap, MonoidHom.comp_apply, completionMap_id, MonoidHom.id_apply,
      map_one] using hx
  refine ⟨{
    χ := χ
    restriction := MonoidHom.ext hrestrict
    depth := ?_
    p := p'
    r := r'
    s := s'
    lamp_p := ?_
    lamp_r := ?_
    lamp_s := ?_
    shift_a := ?_
    defect := hdefect }⟩
  · intro x hx
    rw [← hW.toCompletion_ker, MonoidHom.mem_ker] at hx
    change d (hW.toCompletion x) = 1
    rw [hx, map_one]
  · change χ (Lπ p') = _
    rw [hχ]
    rw [hp', hval p F hp, hμF]
  · change χ (Lπ r') = _
    rw [hχ]
    rw [hr', hval r (F * P) hr, map_mul, hμFP]
  · change χ (Lπ s') = _
    rw [hχ]
    rw [hs', hval s 0 hs, map_zero, map_zero]
    rfl
  · have hu := DFunLike.congr_fun (localizationMap_comp_unit epimorphism) a
    change Lπ (ηF a) = ηW (f a) at hu
    rw [hu, hrestrict, ha]
    rfl

/-- The base instance of (3.2), with all defect witnesses retained in LF. -/
theorem base_input : Nonempty (StepInput (rationalOreTower 0)
    (rationalOreTowerCyclicInclusion 0) 0 (rationalOreTowerDistinguished 0)) := by
  obtain ⟨I⟩ := base_data
  refine ⟨{
    χ := baseRationalToOreDetection.comp I.χ
    isZeta := ?_
    depth := ?_
    p := I.p
    r := I.r
    s := I.s
    h := ηF surfaceFreeY
    hmem := Subgroup.mem_top _
    p_image := ?_
    r_image := ?_
    s_image := ?_
    h_image := ?_
    defect := ?_ }⟩
  · apply MonoidHom.ext
    intro x
    have h := DFunLike.congr_fun I.restriction x
    change I.χ (ηW x) = SemidirectProduct.inr x.right at h
    change baseRationalToOreDetection (I.χ (ηW x)) = _
    rw [h]
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd (map_zero (rationalOreTowerBaseEquivRatFunc).symm)
    · rfl
  · simpa only [Nat.zero_add, Nat.cast_one, Ordinal.opow_one] using
      (show HasLowerCentralDepth I.χ Ordinal.omega0.{0} from I.depth).postcomp baseRationalToOreDetection
  · change baseRationalToOreDetection (I.χ (Lπ I.p)) = _
    rw [I.lamp_p]
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd (map_one (rationalOreTowerBaseEquivRatFunc).symm)
    · rfl
  · change baseRationalToOreDetection (I.χ (Lπ I.r)) = _
    rw [I.lamp_r]
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd baseRationalToOreDetection_variable
    · rfl
  · change baseRationalToOreDetection (I.χ (Lπ I.s)) = 1
    rw [I.lamp_s, map_one]
  · change (baseRationalToOreDetection (I.χ (Lπ (ηF surfaceFreeY)))).right = _
    rw [I.shift_a]
    rfl
  · rw [iteratedResidual_one]
    exact I.defect

/-- Proposition 1.2 at its first positive level. -/
theorem base_coefficients : Nonempty (OreDetectionCoefficients (rationalOreTower 0)
    (rationalOreTowerCyclicInclusion 0) ηW SemidirectProduct.rightHom
    0 (rationalOreTowerDistinguished 0)) := by
  letI : Module (OreTowerGroupAlgebra (rationalOreTower 0)) (⋀[ℚ]^2 (rationalOreTower 0).Fraction) := oreDetectionExteriorModule (rationalOreTower 0)
  letI : Module CyclicRationalGroupRing (⋀[ℚ]^2 (rationalOreTower 0).Fraction) := oreDetectionExteriorModule (rationalOreTower 0)
  letI : Module.Projective CyclicRationalGroupRing (⋀[ℚ]^2 (rationalOreTower 0).Fraction) := oreDetectionExterior_projective (rationalOreTower 0)
  letI : Countable (⋀[ℚ]^2 (rationalOreTower 0).Fraction) := oreDetectionExterior_countable (rationalOreTower 0)
  have hgen : CountablyGeneratedModule CyclicRationalGroupRing (⋀[ℚ]^2 (rationalOreTower 0).Fraction) := fractionExteriorModule_countably_generated ((rationalOreTower 0)).carrier
  obtain ⟨T, hT, hspan⟩ := hgen
  obtain ⟨j, _, hcoinv, hlift⟩ := exists_cyclicSeriesProduct_moduleLift
    (rationalOreTowerCyclicInclusion 0) hW.hzMap SemidirectProduct.rightHom T hT hspan
  letI : Module (OreTowerGroupAlgebra (rationalOreTower 0)) (CyclicSeriesProduct T) := cyclicSeriesProductModule T
  letI := cyclicSeriesProduct_isScalarTower T
  let P := fun n => (cyclicSeriesProductFiltration T n).restrictScalars ℚ
  have hzero : P 0 = ⊤ := by
    ext m
    change m ∈ cyclicSeriesProductFiltration T 0 ↔ m ∈ (⊤ : Submodule ℚ (CyclicSeriesProduct T))
    rw [cyclicSeriesProductFiltration_zero]
    simp
  have hlift' : OreTowerModuleLiftProperty (rationalOreTower 0) (rationalOreTowerCyclicInclusion 0) ηW
      SemidirectProduct.rightHom j ((ω : Ordinal.{0}) ^ (↑(0 + 1 : ℕ) : Ordinal.{0})) := by
    simpa only [Nat.zero_add, Nat.cast_one, Ordinal.opow_one] using hlift
  refine ⟨{
    M := CyclicSeriesProduct T
    addGroup := inferInstance
    rationalModule := inferInstance
    ringModule := cyclicSeriesProductModule T
    j := j
    filtration := P
    zero := hzero
    step := ?_
    inverse := ?_
    strict := ?_
    distinguished := ?_
    injective := ?_
    lift := hlift' }⟩
  · intro n m hm
    change (cyclicSeriesParameter • m) ∈ cyclicSeriesProductFiltration T (n + 1)
    simpa only [cyclicSeriesParameter, sub_smul, one_smul] using
      cyclicSeriesProductFiltration_lower T n (Multiplicative.ofAdd 1) m hm
  · intro m
    have hm : m ∈ cyclicSeriesProductFiltration T 0 := by rw [cyclicSeriesProductFiltration_zero]; trivial
    change (MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd 1)⁻¹ - 1) • m ∈
      cyclicSeriesProductFiltration T 1
    rw [sub_smul, one_smul]
    exact cyclicSeriesProductFiltration_lower T 0 (Multiplicative.ofAdd 1)⁻¹ m hm
  · intro n m hm hmn
    apply hm
    apply (cyclicSeriesProductFiltration_parameter_pow_mem_iff T n 1 m).mp
    simpa only [Nat.add_comm 1 n] using hmn
  · let g := rationalOreTowerDistinguished 0
    let w := wedge ℚ (((rationalOreTower 0)).fractionUnits g : ((rationalOreTower 0)).Fraction) 1
    intro hj
    obtain ⟨v, hv⟩ := (hcoinv w).mp hj
    have hvanish := congrArg (oreDetectionExteriorEvaluation (rationalOreTower 0)) hv
    have hvanish' : oreDetectionExteriorEvaluation (rationalOreTower 0) (MonoidAlgebra.of ℚ ((rationalOreTower 0)).carrier g • v - v) =
        oreDetectionExteriorEvaluation (rationalOreTower 0) w := by
      rw [← hvanish]
      have hs := sub_smul (MonoidAlgebra.of ℚ ((rationalOreTower 0)).carrier g) 1 v
      rw [one_smul] at hs
      exact congrArg (oreDetectionExteriorEvaluation (rationalOreTower 0)) hs.symm
    rw [map_sub, oreDetectionExteriorEvaluation_smul, sub_self] at hvanish'
    exact oreDetectionExteriorEvaluation_distinguished_ne_zero (rationalOreTower 0) g
      (rationalOreTowerDistinguished_ne_one 0) hvanish'.symm
  · apply (oreNumerator_injective_iff (S := (OreTowerGroupAlgebra (rationalOreTower 0))⁰)).mpr
    intro a x y hxy
    apply sub_eq_zero.mp
    apply cyclicSeriesProduct_noTorsion T (a : OreTowerGroupAlgebra (rationalOreTower 0)) (nonZeroDivisors.coe_ne_zero a)
    rw [smul_sub]
    exact sub_eq_zero.mpr hxy

/-- The initial extraction step. -/
theorem detect_base (I : StepInput (rationalOreTower 0)
    (rationalOreTowerCyclicInclusion 0) 0 (rationalOreTowerDistinguished 0)) : PairDetection 0 := by
  obtain ⟨D⟩ := base_coefficients
  exact D.detect hF.localTarget I

/-- The first detecting pair. -/
theorem pair_base : PairDetection 0 := by
  obtain ⟨I⟩ := base_input
  exact detect_base I

end
end HZFormalization.FreeToWreath
