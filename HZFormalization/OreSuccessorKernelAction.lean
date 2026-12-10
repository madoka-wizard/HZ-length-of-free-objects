import HZFormalization.OreTowerVectorLifting
import HZFormalization.SemidirectGroupAlgebraCoinvariants

/-! # Restriction of scalars for a successor coefficient kernel -/

namespace HZFormalization

open scoped nonZeroDivisors

noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{u})

local notation "S" => OreTowerGroupAlgebra C
local notation "T" => OreTowerGroupAlgebra C.successor
local notation "πS" => semidirectGroupAlgebraProjection (divisionSuccessorAction C.fractionUnits)
local notation "ιS" => semidirectGroupAlgebraInclusion (divisionSuccessorAction C.fractionUnits)

theorem oreSuccessor_groupAlgebraProjection_inclusion (a : S) : πS (ιS a) = a := by
  have h : (πS).comp ιS = AlgHom.id ℚ S := by
    apply MonoidAlgebra.algHom_ext
    intro g
    change πS (ιS (MonoidAlgebra.of ℚ C.carrier g)) = MonoidAlgebra.of ℚ C.carrier g
    rw [semidirectGroupAlgebraInclusion_of, semidirectGroupAlgebraProjection_of]
    rfl
  exact DFunLike.congr_fun h a

variable {M : Type*} [AddCommGroup M] [Module (OreTowerGroupAlgebra C.successor) M]
variable (L K : Submodule (OreTowerGroupAlgebra C.successor) M)

/-- The predecessor group algebra acts on the intersection via the complement inclusion. -/
@[implicit_reducible]
def successorIntersectionModule : Module S (L ⊓ K : Submodule T M) :=
  Module.compHom _ (show S →+* T from (ιS).toRingHom)

attribute [local instance] successorIntersectionModule fractionScalarModule

variable [Module C.Fraction K]

/-- The coefficient kernel action factors through the predecessor and extends to its division ring. -/
def SuccessorKernelActionFactors : Prop :=
  ∀ a : T, ∀ x : K, a • x = (oreFractionNumerator S (πS a) : C.Fraction) • x

variable (hact : SuccessorKernelActionFactors C K)

/-- Inclusion of the intersection into the coefficient kernel, linear over the predecessor. -/
def successorIntersectionToKernel : (L ⊓ K : Submodule T M) →ₗ[S] K where
  toFun x := ⟨x.val, x.property.2⟩
  map_add' _ _ := rfl
  map_smul' a x := by
    apply Subtype.ext
    have h := hact (ιS a) (⟨x.val, x.property.2⟩ : K)
    rw [oreSuccessor_groupAlgebraProjection_inclusion C] at h
    have he := congrArg (fun v : K => v.val) h
    exact he

end
end HZFormalization

