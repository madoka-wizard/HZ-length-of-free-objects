import HZFormalization.OreDetectionDatum
import HZFormalization.OreDetectionSeparation
import HZFormalization.DetectionStepThree
import HZFormalization.DetectionCoefficientMap
import HZFormalization.WreathOreResidualDetection

/-! # Lemma 3.1: defect, binary sequences, and selection of the next pair

The coefficient extension is lifted over E. Balanced equations are solved in the
local source K; only their images are sent through f. This retains source witnesses
while producing a detecting map on E. The general coefficient cover is reused.
-/

namespace HZFormalization

open ExteriorSquareProduct
open scoped Ordinal nonZeroDivisors

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 500000
attribute [local instance] OreTowerStage.oreSet fractionScalarModule

variable (C : OreTowerStage.{0})
variable {M : Type} [AddCommGroup M] [Module ℚ M] [Module (OreTowerGroupAlgebra C) M]

local notation "S" => OreTowerGroupAlgebra C
local notation "D" => C.Fraction
local notation "W" => (⋀[ℚ]^2 C.Fraction)
local notation "α" => divisionSuccessorAction C.fractionUnits
local notation "β" => oreCoefficientAction C M

private theorem oreCoefficientAction_sub_id_pow (g : C.carrier) (m : M) (n : ℕ) :
    (((detectionCoefficientAction β g).toLinearMap - LinearMap.id : Module.End ℚ M) ^ n) m =
      (MonoidAlgebra.of ℚ C.carrier g - 1) ^ n • m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ' (MonoidAlgebra.of ℚ C.carrier g - 1), mul_smul]
    change actionAdd β g _ - _ = _
    rw [oreCoefficientAction_apply, sub_smul, one_smul, LinearMap.id_apply]

variable {A G E K : Type} [Group A] [Group G] [Group E] [Group K]
variable [Module (OreTowerGroupAlgebra C) (⋀[ℚ]^2 C.Fraction)] [Countable (⋀[ℚ]^2 C.Fraction)]
variable {aToC : A →* C.carrier} {η : G →* E} {ζ : G →* A} {f : K →* E} {k : ℕ} {g : C.carrier}

set_option quotPrecheck false in
local notation "δ" => ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0}))
local notation "parameter" => (MonoidAlgebra.of ℚ C.carrier g - 1)

/-- Lemma 3.1, in the coefficient-cover formulation used by the underlying library. -/
theorem oreDetectionStep_of_filteredLift_along (hK : IsHZLocal K)
    (I : OreDetectionInputAlong C aToC η ζ f k g) (hW : OreWedgeAction C)
    (j : W →ₗ[S] M) (P : ℕ → Submodule ℚ M) (hzero : P 0 = ⊤)
    (hstep : ∀ n m, m ∈ P n → parameter • m ∈ P (n + 1))
    (hinv : ∀ m : M, (MonoidAlgebra.of ℚ C.carrier g⁻¹ - 1) • m ∈ P 1)
    (hgrade : ∀ (n : ℕ) (m : M), m ∉ P 1 → parameter ^ n • m ∉ P (n + 1))
    (hw : j (wedge ℚ (C.fractionUnits g : D) 1) ∉ P 1)
    (hinj : Function.Injective (oreModuleLocalizationUnit C (M := M)))
    (hlift : OreTowerModuleLiftProperty C aToC η ζ j δ) :
    ∃ ρ : E →* OreDetectionPairGroup C,
      IsZetaMap η ζ (SemidirectProduct.inr.comp aToC) ρ ∧ HasLowerCentralDepth ρ (δ * 2) ∧
      ∃ c d : K, c ∈ iteratedResidual K (k + 1) ∧ d ∈ iteratedResidual K (k + 1) ∧
        ρ (f c) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) ∧
        ρ (f d) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) := by
  let datum := oreDetectionDatum C aToC hW
  have hδ : δ ≠ 0 := (Ordinal.opow_pos _ Ordinal.omega0_pos).ne'
  obtain ⟨l, hζ, hl, hd⟩ := hlift C.successor.carrier datum I.χ I.isZeta δ hδ I.depth
  let e := oreDetectionDatumComparison C aToC hW j
  let ΞW := e.toMonoidHom.comp l
  let Ξ := ΞW.comp f
  let jQ := j.toAddMonoidHom.toRatLinearMap
  let hc := oreDetectionHalfPairing_equivariant C hW j
  let pr := bilinearSemidirectProjection α β (detectionHalfPairing jQ) hc
  have hpr : pr.comp ΞW = I.χ := by
    change pr.comp (e.toMonoidHom.comp l) = _
    rw [← MonoidHom.comp_assoc]
    exact hl
  have hχ (x : K) : pr (Ξ x) = I.χ (f x) := DFunLike.congr_fun hpr (f x)
  have hprojDepth : HasLowerCentralDepth (pr.comp Ξ) δ := by
    intro x hx
    exact (hχ x).trans (I.depth (lowerCentral_mem_map f hx))
  have hshift : (Ξ I.h).right = g := (congrArg SemidirectProduct.right (hχ I.h)).trans I.h_image
  let z := inverseFirstCommutator I.r I.p * inverseFirstCommutator I.s I.h
  have hdefect : (P 1).mkQ (Ξ z).left.central = (P 1).mkQ (j (wedge ℚ (C.fractionUnits g : D) 1)) := by
    have hright : (pr (Ξ I.h)).right = g := (congrArg SemidirectProduct.right (hχ I.h)).trans I.h_image
    have hp : pr (Ξ I.p) = ⟨Multiplicative.ofAdd (1 : D), 1⟩ := (hχ I.p).trans I.p_image
    have hr : pr (Ξ I.r) = ⟨Multiplicative.ofAdd (C.fractionUnits g : D), 1⟩ := (hχ I.r).trans I.r_image
    have hs : pr (Ξ I.s) = 1 := (hχ I.s).trans I.s_image
    unfold z inverseFirstCommutator
    simp only [map_mul, map_inv]
    exact detection_surface_defect_mod α β jQ hc (Ξ I.r) (Ξ I.p) (Ξ I.s) (Ξ I.h)
      (C.fractionUnits g : D) 1 g hr hp hs hright (P 1) (fun m => by
        simpa only [oreCoefficientAction_apply, sub_smul, one_smul] using hinv m)
  have hv : (Ξ z).left.central ∉ P 1 := by
    intro hz
    apply hw
    exact (Submodule.Quotient.mk_eq_zero (P 1)).mp
      (hdefect.symm.trans ((Submodule.Quotient.mk_eq_zero (P 1)).mpr hz))
  obtain ⟨T, hT, hvals⟩ := exists_uncountable_detection_coefficients α β jQ hc hK k Ξ hprojDepth
    z I.defect ⟨I.h, I.hmem⟩ P hzero (by
      intro n m hm
      change actionAdd β (Ξ I.h).right m - m ∈ P (n + 1)
      rw [hshift]
      simpa only [oreCoefficientAction_apply, sub_smul, one_smul] using hstep n m hm) (by
      intro n
      change (((detectionCoefficientAction β (Ξ I.h).right).toLinearMap - LinearMap.id : Module.End ℚ M) ^ n)
        (Ξ z).left.central ∉ P (n + 1)
      rw [hshift, oreCoefficientAction_sub_id_pow]
      exact hgrade n _ hv)
  obtain ⟨x, hx, y, hy, ℓ, hℓj, hℓx, hℓy⟩ := exists_oreLinearPair_of_uncountable C j hinj T hT
  obtain ⟨c, hcm, hxc⟩ := hvals x hx
  obtain ⟨d, hdm, hyd⟩ := hvals y hy
  let φ := detectionCoefficientMap α β (oreDetectionPairAction C) jQ hc ℓ.toAddMonoidHom
    (fun b m => ℓ.map_smul (MonoidAlgebra.of ℚ C.carrier b) m) hℓj
  have hσ : (φ.comp e.toMonoidHom).comp (datum.extensionSigma j) = SemidirectProduct.inr.comp aToC := by
    apply MonoidHom.ext
    intro a
    change φ (e (datum.extensionSigma j a)) = _
    rw [oreDetectionDatumComparison_sigma]
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd (map_zero ℓ)
    · rfl
  refine ⟨φ.comp ΞW, ?_, ?_, c, d, hcm, hdm, ?_, ?_⟩
  · simpa only [ΞW, ← MonoidHom.comp_assoc] using hζ.postcomp (φ.comp e.toMonoidHom) hσ
  · rw [Ordinal.mul_two]
    exact (hd.postcomp e.toMonoidHom).postcomp φ
  · change φ (Ξ c) = _
    rw [hxc]
    exact congrArg SemidirectProduct.inl (congrArg Multiplicative.ofAdd hℓx)
  · change φ (Ξ d) = _
    rw [hyd]
    exact congrArg SemidirectProduct.inl (congrArg Multiplicative.ofAdd hℓy)

end
end HZFormalization
