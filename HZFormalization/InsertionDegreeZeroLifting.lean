import HZFormalization.AdicModuleLimitExact
import HZFormalization.FilteredStageLifting
import HZFormalization.InsertionTruncationGrade
import HZFormalization.InsertionTruncationNumerator
import HZFormalization.OreSuccessorFilteredLifting

/-! # Lifting from the degree-zero insertion truncation -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule successorIntersectionModule

variable (C : OreTowerStage.{0}) (V : Type) [AddCommGroup V] [Module ℚ V]
  {A G E H U : Type} [Group A] [Group G] [Group E] [Group H] [AddCommGroup U]
  [Module (OreTowerGroupAlgebra C.successor) U]
  {aToC : A →* C.carrier} {η : G →* E} {ζ : G →* A}

local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor
local notation "F" => insertionSuccessorFiltration C V
local notation "Vprod" => InsertionModule C V
local notation "P" n => (insertionTruncationNumerator C V n ⊓ insertionTruncationKernel C V n :
  Submodule T (Vprod ⧸ F (n + 1)))

/-- The shift which starts at the first nontrivial insertion truncation is still complete. -/
theorem insertionFiltrationLimitUnit_shift_bijective :
    Function.Bijective (moduleFiltrationLimitUnit (R := T) (M := Vprod) (fun n => F (n + 1))
      (fun _ _ h => insertionSuccessorFiltration_antitone C V (Nat.succ_le_succ h))) := by
  let hF := insertionSuccessorFiltration_antitone C V
  let F' := fun n => F (n + 1)
  let hF' : Antitone F' := fun _ _ h => hF (Nat.succ_le_succ h)
  let e := moduleFiltrationLimitCofinalEquiv (hF := hF) (hE := hF')
    (fun n => n + 1) id (fun _ _ h => Nat.succ_le_succ h) monotone_id
    (fun _ => le_rfl) (fun n => hF (Nat.le_succ n))
  change Function.Bijective (moduleFiltrationLimitUnit F' hF')
  have he : (moduleFiltrationLimitUnit F' hF' : Vprod → moduleFiltrationLimit F' hF') =
      e ∘ moduleFiltrationLimitUnit F hF :=
    funext fun x => (moduleFiltrationLimitCofinalEquiv_unit
      (hF := hF) (hE := hF') (fun n => n + 1) id
      (fun _ _ h => Nat.succ_le_succ h) monotone_id (fun _ => le_rfl)
      (fun n => hF (Nat.le_succ n)) x).symm
  rw [he]
  exact e.bijective.comp (insertionFiltrationLimitUnit_bijective C V)

/-- Successor lifting starting from the degree-zero truncation, with the projection retained.
Only the positive-degree numerator grades enter this lift. -/
theorem exists_zetaLift_insertionFromGradeZero (δ : Ordinal.{v})
    (hprev : OreTowerVectorLiftProperty C aToC η ζ δ)
    (D : OreTowerDatum C.successor (C.successorInclusion.comp aToC) H U) (j : U →ₗ[T] Vprod)
    (hpos : ∀ n (hn : 0 < n), j.range ≤ insertionSuccessorPartialProduct C V n hn)
    (hproj : ∀ n, Module.Projective S (P (n + 1)))
    (hcount : ∀ n, CountablyGeneratedModule S (P (n + 1)))
    (g : E →* D.Extension ((F 1).mkQ.comp j))
    (hg : IsZetaMap η ζ (D.extensionSigma ((F 1).mkQ.comp j)) g)
    (α : Ordinal.{v}) (hα : α ≠ 0) (hd : HasLowerCentralDepth g α) :
    ∃ l : E →* D.Extension j, IsZetaMap η ζ (D.extensionSigma j) l ∧
      (D.extensionMap j (F 1).mkQ).comp l = g ∧ HasLowerCentralDepth l (α + δ * Ordinal.omega0) := by
  let F' := fun n => F (n + 1)
  let hF' : Antitone F' := fun _ _ h => insertionSuccessorFiltration_antitone C V (Nat.succ_le_succ h)
  apply exists_zetaLift_completeFilteredSteps D j F' hF' δ
    (insertionFiltrationLimitUnit_shift_bijective C V) _ g hg α hα hd
  intro n g' hg' β hβ hd'
  let e := Submodule.factor (hF' (Nat.le_succ n))
  letI : Module C.Fraction e.ker := insertionTruncationKernelDivisionModule C V (n + 1)
  have he : e.comp ((F' (n + 1)).mkQ.comp j) = (F' n).mkQ.comp j :=
    LinearMap.ext fun x => Submodule.factor_mk (hF' (Nat.le_succ n)) (j x)
  have hj : ((F' (n + 1)).mkQ.comp j).range ≤ insertionTruncationNumerator C V (n + 1) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨j x, hpos (n + 1) (Nat.succ_pos n) (LinearMap.mem_range_self j x), rfl⟩
  exact exists_zetaLift_successor_surjective C δ hprev D ((F' (n + 1)).mkQ.comp j)
    e (Submodule.factor_surjective (hF' (Nat.le_succ n))) ((F' n).mkQ.comp j) he
    (insertionTruncationNumerator C V (n + 1)) (insertionTruncationKernel_smul C V (n + 1))
    (insertionTruncationNumerator_sup_factorKer C V (n + 1)) hj (hproj n) (hcount n)
    (TwistedFiltration.transition D j F' hF' (Nat.le_succ n)) (fun _ => rfl) g' hg' β hβ hd'

end
end HZFormalization
