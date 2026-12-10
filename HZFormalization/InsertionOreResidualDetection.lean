import HZFormalization.InsertionNormalAction
import HZFormalization.InsertionSuccessorLifting
import HZFormalization.InsertionTorsionFree
import HZFormalization.OreDetectionExteriorInvariance
import HZFormalization.OreDetectionCoefficients

/-! # Residual detection with the successor insertion cover -/

namespace HZFormalization

open ExteriorSquareProduct
open scoped Ordinal nonZeroDivisors

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule oreDetectionExteriorModule
  successorIntersectionModule

variable (C : OreTowerStage.{0})

local notation "B" => C.successor.carrier
local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor
local notation "W" => (⋀[ℚ]^2 C.successor.Fraction)
local notation "α" => divisionSuccessorAction C.fractionUnits
local notation "T'" => MonoidAlgebra ℚ (Multiplicative C.Fraction ⋊[α] C.carrier)
local notation "g" => SemidirectProduct.inl (φ := α) (Multiplicative.ofAdd (1 : C.Fraction))

local instance successorExteriorModuleOverSemidirect : Module T' W :=
  oreDetectionExteriorModule C.successor

/-- Evaluation of the successor exterior square kills the normal-factor relations. -/
theorem oreDetectionExteriorEvaluation_normalFactorRelations_le_ker :
    normalFactorRelations α W ≤ LinearMap.ker (oreDetectionExteriorEvaluation C.successor) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨p, w⟩, rfl⟩
  change oreDetectionExteriorEvaluation C.successor
    (MonoidAlgebra.of ℚ B (SemidirectProduct.inl (φ := α) p) • w - w) = 0
  rw [map_sub, oreDetectionExteriorEvaluation_smul, sub_self]

private theorem insertionCover_distinguished_not_mem (V : Type) [AddCommGroup V] [Module ℚ V]
    (j : W →ₗ[T] InsertionModule C V)
    (j₀ : (W ⧸ normalFactorRelations α W) →ₗ[ℚ] insertionBaseGrade C V)
    (hj₀ : Function.Injective j₀)
    (hcoord : ∀ x, (j₀ ((normalFactorRelations α W).mkQ x)).val = j x 0) :
    j (wedge ℚ (C.successor.fractionUnits g : C.successor.Fraction) 1) ∉ insertionFiltration C V 1 := by
  let w := wedge ℚ (C.successor.fractionUnits g : C.successor.Fraction) 1
  intro h
  have hz : j₀ ((normalFactorRelations α W).mkQ w) = 0 :=
    Subtype.ext ((hcoord w).trans (h 0 Nat.zero_lt_one))
  have hmem : w ∈ normalFactorRelations α W :=
    (Submodule.Quotient.mk_eq_zero _).mp (hj₀ (hz.trans (map_zero j₀).symm))
  have hg : g ≠ (1 : B) := by
    intro he
    exact one_ne_zero (congrArg (fun b : B => b.left.toAdd) he)
  exact oreDetectionExteriorEvaluation_distinguished_ne_zero C.successor g hg
    (oreDetectionExteriorEvaluation_normalFactorRelations_le_ker C hmem)

variable {A G E K : Type} [Group A] [Group G] [Group E] [Group K]
  {f : K →* E} {aToC : A →* C.carrier} {η : G →* E} {ζ : G →* A}

/-- The successor case of Proposition 6.20, with the concrete insertion cover and its
projective, countably generated numerator grades. -/
theorem insertion_oreDetectionCoefficients (k : ℕ)
    (hprev : OreTowerVectorLiftProperty C aToC η ζ ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0})))
    (hgrades : ∀ (V : Type) [AddCommGroup V] [Module ℚ V], Countable V → ∀ n : ℕ,
      let P : Submodule T (InsertionModule C V ⧸ insertionSuccessorFiltration C V (n + 1)) :=
        insertionTruncationNumerator C V n ⊓ insertionTruncationKernel C V n
      Module.Projective S P ∧ CountablyGeneratedModule S P) :
    Nonempty (OreDetectionCoefficients C.successor (C.successorInclusion.comp aToC)
      η ζ (k + 1) g) := by
  letI : Module.Projective T W := oreDetectionExterior_projective C.successor
  letI : Countable W := oreDetectionExterior_countable C.successor
  letI : IsScalarTower ℚ T W := inferInstanceAs (IsScalarTower ℚ T (FractionExteriorModule B))
  letI : Module.Projective T' W := inferInstanceAs (Module.Projective T W)
  letI : IsScalarTower ℚ T' W := inferInstanceAs (IsScalarTower ℚ T W)
  have hgen : CountablyGeneratedModule T W := fractionExteriorModule_countably_generated B
  obtain ⟨s, hs, hspan⟩ := hgen
  obtain ⟨hcount, j, j₀, _, hj₀, hzero, hpos, hcoord⟩ := exists_insertionProjectiveCover C s hs hspan
  letI : Countable s := hcount
  let V := s →₀ ℚ
  have hV : Countable V := inferInstance
  let P := insertionFiltration C V
  have hP0 : P 0 = ⊤ := by
    ext x
    exact ⟨fun _ => Submodule.mem_top, fun _ n hn => (Nat.not_lt_zero n hn).elim⟩
  have hlift := oreTowerModuleLiftProperty_insertionSuccessor C V _ hprev j hzero hpos
    (fun n => (hgrades V hV n).1) (fun n => (hgrades V hV n).2)
  have he : ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0})) * ω =
      (ω : Ordinal.{0}) ^ (↑(k + 2) : Ordinal.{0}) := by
    rw [← Ordinal.opow_succ, ← Ordinal.natCast_succ (k + 1)]
  rw [he] at hlift
  refine ⟨{
    M := InsertionModule C V
    addGroup := inferInstance
    rationalModule := inferInstance
    ringModule := insertionSuccessorModule C V
    j := j
    filtration := P
    zero := hP0
    step := ?_
    inverse := ?_
    strict := ?_
    distinguished := insertionCover_distinguished_not_mem C V j j₀ hj₀ hcoord
    injective := ?_
    lift := hlift }⟩
  · exact insertionNormalDifference_lower C V (Multiplicative.ofAdd (1 : C.Fraction))
  · intro x
    have hx : x ∈ P 0 := by rw [hP0]; exact Submodule.mem_top
    let p : Multiplicative C.Fraction := Multiplicative.ofAdd 1
    have hgi : g⁻¹ = SemidirectProduct.inl (φ := α) p⁻¹ :=
      (map_inv (SemidirectProduct.inl (φ := α)) p).symm
    rw [hgi]
    exact insertionNormalDifference_lower C V p⁻¹ 0 x hx
  · intro n x hx
    have hx0 : x 0 ≠ 0 := by
      intro hz
      apply hx
      intro i hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst i
      exact hz
    rw [insertionNormalDifference_pow]
    exact insertionExpAction_unit_sub_id_pow_not_mem C V n x hx0
  · exact insertionOreLocalizationUnit_injective C V

end
end HZFormalization
