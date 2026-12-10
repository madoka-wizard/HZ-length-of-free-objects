import HZFormalization.CentralFiltrationLifting
import HZFormalization.OreSuccessorLifting

/-! # Filtered depth lifting at the successor stage -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet successorIntersectionModule

variable (C : OreTowerStage.{u}) {U M N : Type u}
  [AddCommGroup U] [AddCommGroup M] [AddCommGroup N]
  [Module (OreTowerGroupAlgebra C.successor) U] [Module (OreTowerGroupAlgebra C.successor) M]
  [Module (OreTowerGroupAlgebra C.successor) N]

local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor

/-- A numerator submodule and fraction action that allow a lift across one coefficient quotient. -/
structure OreSuccessorLayer (f : U →ₗ[T] M) (e : M →ₗ[T] N) where
  numerator : Submodule T M
  kernelModule : Module C.Fraction e.ker
  actionFactors : letI := kernelModule; SuccessorKernelActionFactors C e.ker
  sum_eq_top : numerator ⊔ e.ker = ⊤
  range_le : f.range ≤ numerator
  projective : Module.Projective S (numerator ⊓ e.ker : Submodule T M)
  countablyGenerated : CountablyGeneratedModule S (numerator ⊓ e.ker : Submodule T M)

variable {A G E : Type u} [Group A] [Group G] [Group E]
  {aToC : A →* C.carrier} {η : G →* E} {ζ : G →* A}

/-- Once every filtration layer has the data of Lemma 6.16, the complete coefficient module
has the lifting property of Proposition 6.14 at the successor depth. -/
theorem oreTowerModuleLiftProperty_successor_of_completeFiltration (δ : Ordinal.{v})
    (hprev : OreTowerVectorLiftProperty C aToC η ζ δ) (f : U →ₗ[T] M)
    (F : ℕ → Submodule T M) (hF : Antitone F) (hzero : F 0 = ⊤)
    (hbij : Function.Bijective (moduleFiltrationLimitUnit F hF))
    (layers : ∀ n, OreSuccessorLayer C ((F (n + 1)).mkQ.comp f)
      (Submodule.factor (hF (Nat.le_succ n)))) :
    OreTowerModuleLiftProperty C.successor (C.successorInclusion.comp aToC) η ζ f
      (δ * (Ordinal.omega0 : Ordinal.{v})) := by
  apply oreTowerModuleLiftProperty_of_completeFiltration f F hF hbij
  apply oreTowerModuleLiftProperty_of_filteredSteps δ f F hF hzero
  intro H _ D n g hζ α hα hd
  let e := Submodule.factor (hF (Nat.le_succ n))
  let L := layers n
  letI := L.kernelModule
  have he : e.comp ((F (n + 1)).mkQ.comp f) = (F n).mkQ.comp f :=
    LinearMap.ext fun u => Submodule.factor_mk (hF (Nat.le_succ n)) (f u)
  exact exists_zetaLift_successor_surjective C δ hprev D ((F (n + 1)).mkQ.comp f)
    e (Submodule.factor_surjective (hF (Nat.le_succ n))) ((F n).mkQ.comp f) he
    L.numerator L.actionFactors L.sum_eq_top L.range_le L.projective L.countablyGenerated
    (TwistedFiltration.transition D f F hF (Nat.le_succ n)) (fun _ => rfl) g hζ α hα hd

end
end HZFormalization
