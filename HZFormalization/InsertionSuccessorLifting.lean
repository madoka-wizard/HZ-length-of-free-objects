import HZFormalization.InsertionTruncationGrade
import HZFormalization.InsertionTruncationNumerator
import HZFormalization.InsertionProjectiveCover
import HZFormalization.OreSuccessorFilteredLifting

/-! # Depth lifting for the concrete successor insertion module -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule successorIntersectionModule

variable (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V]
  {A G E U : Type} [Group A] [Group G] [Group E] [AddCommGroup U]
  [Module (OreTowerGroupAlgebra C.successor) U]
  {aToC : A →* C.carrier} {η : G →* E} {ζ : G →* A}

local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor
local notation "F" => insertionSuccessorFiltration C V
local notation "M" => InsertionModule C V
local notation "P" n => (insertionTruncationNumerator C V n ⊓ insertionTruncationKernel C V n :
  Submodule T (M ⧸ F (n + 1)))

/-- Proposition 6.14(4) at the successor stage, for the cover of Lemma 6.13 and
the projective, countably generated numerator grades. -/
theorem oreTowerModuleLiftProperty_insertionSuccessor (δ : Ordinal.{v})
    (hprev : OreTowerVectorLiftProperty C aToC η ζ δ) (j : U →ₗ[T] M)
    (hzero : j.range ≤ insertionSuccessorBaseProduct C V)
    (hpos : ∀ n (hn : 0 < n), j.range ≤ insertionSuccessorPartialProduct C V n hn)
    (hproj : ∀ n, Module.Projective S (P n))
    (hcount : ∀ n, CountablyGeneratedModule S (P n)) :
    OreTowerModuleLiftProperty C.successor (C.successorInclusion.comp aToC) η ζ j
      (δ * (Ordinal.omega0 : Ordinal.{v})) := by
  apply oreTowerModuleLiftProperty_successor_of_completeFiltration C δ hprev j F
    (insertionSuccessorFiltration_antitone C V) (insertionSuccessorFiltration_zero C V)
    (insertionFiltrationLimitUnit_bijective C V)
  intro n
  exact {
    numerator := insertionTruncationNumerator C V n
    kernelModule := insertionTruncationKernelDivisionModule C V n
    actionFactors := insertionTruncationKernel_smul C V n
    sum_eq_top := insertionTruncationNumerator_sup_factorKer C V n
    range_le := insertionTruncationNumerator_range_le C V j hzero hpos n
    projective := hproj n
    countablyGenerated := hcount n }

/-- The projective covers of Lemma 6.13 and the successor lift imply the vector-space lifting
property at the next stage. -/
theorem oreTowerVectorLiftProperty_insertionSuccessor (δ : Ordinal.{v})
    (hprev : OreTowerVectorLiftProperty C aToC η ζ δ)
    (hgrades : ∀ (V : Type) [AddCommGroup V] [Module ℚ V], Countable V → ∀ n : ℕ,
      let P' : Submodule T (InsertionModule C V ⧸ insertionSuccessorFiltration C V (n + 1)) :=
        insertionTruncationNumerator C V n ⊓ insertionTruncationKernel C V n
      Module.Projective S P' ∧ CountablyGeneratedModule S P') :
    OreTowerVectorLiftProperty C.successor (C.successorInclusion.comp aToC) η ζ
      (δ * (Ordinal.omega0 : Ordinal.{v})) := by
  apply oreTowerVectorLiftProperty_of_moduleCovers
  intro X _ _ hproj hgen
  letI : Module ℚ X := Module.compHom X (algebraMap ℚ T)
  letI : IsScalarTower ℚ T X := IsScalarTower.of_compHom ℚ T X
  letI : Module.Projective T X := hproj
  let T' := MonoidAlgebra ℚ (Multiplicative C.Fraction ⋊[divisionSuccessorAction C.fractionUnits] C.carrier)
  letI : Module T' X := inferInstanceAs (Module T X)
  letI : IsScalarTower ℚ T' X := inferInstanceAs (IsScalarTower ℚ T X)
  letI : Module.Projective T' X := hproj
  obtain ⟨s, hs, hspan⟩ := hgen
  obtain ⟨hc, j, _, hj, _, hzero, hpos, _⟩ := exists_insertionProjectiveCover C s hs hspan
  letI : Countable s := hc
  let W := s →₀ ℚ
  have hW : Countable W := inferInstance
  exact ⟨InsertionModule C W, inferInstance, insertionSuccessorModule C W, j, hj,
    oreTowerModuleLiftProperty_insertionSuccessor C W δ hprev j hzero hpos
      (fun n => (hgrades W hW n).1) (fun n => (hgrades W hW n).2)⟩

end
end HZFormalization
