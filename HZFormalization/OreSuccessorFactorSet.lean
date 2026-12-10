import HZFormalization.OreSuccessorKernelAction
import HZFormalization.SubmoduleNormalizedSection

/-! # The lower-stage factor set for a successor coefficient extension -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet successorIntersectionModule fractionScalarModule

variable (C : OreTowerStage.{u})

local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor
local notation "πS" => semidirectGroupAlgebraProjection (divisionSuccessorAction C.fractionUnits)
local notation "ιS" => semidirectGroupAlgebraInclusion (divisionSuccessorAction C.fractionUnits)

variable {M : Type*} [AddCommGroup M] [Module (OreTowerGroupAlgebra C.successor) M]
variable (L K : Submodule (OreTowerGroupAlgebra C.successor) M)

variable [Module C.Fraction K] (hact : SuccessorKernelActionFactors C K)

variable {A H U : Type*} [Group A] [Group H] [AddCommGroup U] [Module (OreTowerGroupAlgebra C.successor) U]
variable {aToC : A →* C.carrier}
variable (D : OreTowerDatum C.successor (C.successorInclusion.comp aToC) H U)

local notation "P" => (L ⊓ K : Submodule T M)
local notation "c₀" f => OreTowerDatum.pushCocycle D (M := M) f
local notation "q" => LinearMap.toAddMonoidHom (Submodule.mkQ K)
local notation "hq" => OreTowerDatum.coefficientAction_linear D (M := M) (N := M ⧸ K) (Submodule.mkQ K)
local notation "Y" f => TwistedExtension (ActionCocycle.map (c₀ f) (q) (hq))
local notation "s₀" h => submoduleNormalizedSection L K h
local notation "ρ₀" => MonoidHom.comp (oreSuccessorProjection C) (OreTowerDatum.rho D)

omit [Module C.Fraction K] in
private theorem factorSet_preimage (f : U →ₗ[T] M) (hsum : L ⊔ K = ⊤) (hf : f.range ≤ L)
    (x y : Y f) :
    ∃ p : P, (P).subtype.toAddMonoidHom p = TwistedFactorSet.defect (c₀ f) q hq (s₀ hsum) x y := by
  let w := TwistedFactorSet.defect (c₀ f) q hq (s₀ hsum) x y
  have hK : w ∈ K := (Submodule.Quotient.mk_eq_zero K).mp
    (TwistedFactorSet.defect_mem_ker (c₀ f) q hq (s₀ hsum) x y)
  have hL : w ∈ L := by
    change (s₀ hsum).lift x.coefficient + MonoidAlgebra.of ℚ C.successor.carrier (D.rho x.base) •
      (s₀ hsum).lift y.coefficient + f (D.cocycle.value x.base y.base) -
        (s₀ hsum).lift (x * y).coefficient ∈ L
    exact L.sub_mem
      (L.add_mem (L.add_mem (submoduleNormalizedSection_mem L K hsum _)
        (L.smul_mem _ (submoduleNormalizedSection_mem L K hsum _))) (hf ⟨_, rfl⟩))
      (submoduleNormalizedSection_mem L K hsum _)
  exact ⟨⟨w, hL, hK⟩, rfl⟩

include hact in
private theorem factorKernel_action (h : H) (x : K) :
    (K.subtype.toAddMonoidHom) (((groupAlgebraModuleAction C.carrier K).comp ρ₀) h x) =
      D.coefficientAction M h (K.subtype.toAddMonoidHom x) := by
  have he := hact (MonoidAlgebra.of ℚ C.successor.carrier (D.rho h)) x
  have hp : πS (MonoidAlgebra.of ℚ C.successor.carrier (D.rho h)) = MonoidAlgebra.of ℚ C.carrier (ρ₀ h) :=
    semidirectGroupAlgebraProjection_of (divisionSuccessorAction C.fractionUnits) (D.rho h)
  rw [hp] at he
  exact (congrArg Subtype.val he).symm

include hact in
private theorem factorIntersection_action (h : H) (x : P) :
    ((P).subtype.toAddMonoidHom) (((groupAlgebraModuleAction C.carrier P).comp ρ₀) h x) =
      D.coefficientAction M h ((P).subtype.toAddMonoidHom x) := by
  let j := successorIntersectionToKernel C L K hact
  have he := congrArg Subtype.val (j.map_smul (MonoidAlgebra.of ℚ C.carrier (ρ₀ h)) x)
  exact he.trans (factorKernel_action C K hact D h (j x))

include hact in
/-- The predecessor-stage datum on the quotient extension in Lemma 6.16. -/
def successorFactorDatum (f : U →ₗ[T] M) (hsum : L ⊔ K = ⊤) (hf : f.range ≤ L) :
    @OreTowerDatum C A _ aToC (D.Extension (K.mkQ.comp f)) P _ _
      (successorIntersectionModule C L K) := by
  let σ : A →* D.Extension (K.mkQ.comp f) := D.extensionSigma (K.mkQ.comp f)
  let ρ : D.Extension (K.mkQ.comp f) →* C.carrier := (ρ₀).comp (D.extensionProjection (K.mkQ.comp f))
  have hr : ρ.comp σ = aToC := by
    apply MonoidHom.ext
    intro a
    change oreSuccessorProjection C (D.rho (D.sigma a)) = aToC a
    rw [show D.rho (D.sigma a) = C.successorInclusion (aToC a) from DFunLike.congr_fun D.rho_sigma a]
    exact DFunLike.congr_fun (oreSuccessorProjection_comp_inclusion C) (aToC a)
  let c : ActionCocycle ((groupAlgebraModuleAction C.carrier P).comp ρ) :=
    TwistedFactorSet.cocycle (c₀ f) q hq (s₀ hsum) ((groupAlgebraModuleAction C.carrier P).comp ρ₀)
      (P).subtype.toAddMonoidHom Subtype.val_injective (factorIntersection_action C L K hact D)
      (factorSet_preimage C L K D f hsum hf)
  refine ⟨σ, ρ, hr, c, ?_⟩
  intro a b
  exact TwistedFactorSet.cocycle_sigma (c₀ f) q hq (s₀ hsum) D.sigma
    (fun a b => by rw [OreTowerDatum.pushCocycle_value, D.cocycle_sigma, map_zero])
    ((groupAlgebraModuleAction C.carrier P).comp ρ₀) (P).subtype.toAddMonoidHom Subtype.val_injective
    (factorIntersection_action C L K hact D) (factorSet_preimage C L K D f hsum hf) a b

omit [Module C.Fraction K] in
private theorem factorKernel_exact (m : M) : q m = 0 ↔ ∃ x : K, K.subtype.toAddMonoidHom x = m := by
  change (Submodule.Quotient.mk m : M ⧸ K) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.property⟩

/-- The isomorphism in Lemma 6.16 from the predecessor datum extended by the fraction kernel. -/
def successorFactorComparison (f : U →ₗ[T] M) (hsum : L ⊔ K = ⊤) (hf : f.range ≤ L) :
    (successorFactorDatum C L K hact D f hsum hf).Extension (successorIntersectionToKernel C L K hact) ≃* D.Extension f :=
  TwistedFactorSet.comparisonEquiv (c₀ f) q hq (s₀ hsum) ((groupAlgebraModuleAction C.carrier K).comp ρ₀)
    K.subtype.toAddMonoidHom Subtype.val_injective
    (factorKernel_action C K hact D) (factorKernel_exact C K) _ (fun x y =>
      TwistedFactorSet.cocycle_value (c₀ f) q hq (s₀ hsum) ((groupAlgebraModuleAction C.carrier P).comp ρ₀)
        (P).subtype.toAddMonoidHom Subtype.val_injective
        (factorIntersection_action C L K hact D) (factorSet_preimage C L K D f hsum hf) x y)

theorem successorFactorComparison_over (f : U →ₗ[T] M) (hsum : L ⊔ K = ⊤) (hf : f.range ≤ L) :
    (D.extensionMap f K.mkQ).comp (successorFactorComparison C L K hact D f hsum hf).toMonoidHom =
      (successorFactorDatum C L K hact D f hsum hf).extensionProjection (successorIntersectionToKernel C L K hact) := by
  apply MonoidHom.ext
  intro x
  exact TwistedFactorSet.comparisonEquiv_over (c₀ f) q hq (s₀ hsum) _ K.subtype.toAddMonoidHom Subtype.val_injective
    (factorKernel_action C K hact D) (factorKernel_exact C K) _ _ x

theorem successorFactorComparison_sigma (f : U →ₗ[T] M) (hsum : L ⊔ K = ⊤) (hf : f.range ≤ L) :
    (successorFactorComparison C L K hact D f hsum hf).toMonoidHom.comp
      ((successorFactorDatum C L K hact D f hsum hf).extensionSigma (successorIntersectionToKernel C L K hact)) =
      D.extensionSigma f := by
  apply MonoidHom.ext
  intro a
  exact TwistedFactorSet.comparisonEquiv_sigma (c₀ f) q hq (s₀ hsum) D.sigma _ K.subtype.toAddMonoidHom Subtype.val_injective
    (factorKernel_action C K hact D) (factorKernel_exact C K) _ _ a

end
end HZFormalization

