import HZFormalization.OreTowerDatum

/-! # Split tower data and their semidirect-product interpretation -/

namespace HZFormalization

noncomputable section

/-- The group action of a group algebra module, expressed on the multiplicative type alias. -/
def splitDatumModuleMulAction (B M : Type*) [Group B] [AddCommGroup M]
    [Module (MonoidAlgebra ℚ B) M] : B →* MulAut (Multiplicative M) where
  toFun b := (groupAlgebraModuleAction B M b).toMultiplicative
  map_one' := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd
    (DFunLike.congr_fun (map_one (groupAlgebraModuleAction B M)) x.toAdd)
  map_mul' b c := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd
    (DFunLike.congr_fun (map_mul (groupAlgebraModuleAction B M) b c) x.toAdd)

variable (C : OreTowerStage) {A : Type*} [Group A] (aToC : A →* C.carrier)
  (U : Type*) [AddCommGroup U] [Module (OreTowerGroupAlgebra C) U]

/-- The datum on the base group with its identity projection and zero cocycle. -/
def oreSplitDatum : OreTowerDatum C aToC C.carrier U where
  sigma := aToC
  rho := MonoidHom.id _
  rho_sigma := rfl
  cocycle :=
    { value := fun _ _ => 0
      one_left := fun _ => rfl
      one_right := fun _ => rfl
      cocycle := fun a b c => by rw [map_zero] }
  cocycle_sigma := fun _ _ => rfl

variable {U} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module (OreTowerGroupAlgebra C) M] [Module (OreTowerGroupAlgebra C) N]

/-- The coefficient extension of a split datum is the corresponding semidirect product. -/
def oreSplitDatumExtensionEquiv (f : U →ₗ[OreTowerGroupAlgebra C] M) :
    (oreSplitDatum C aToC U).Extension f ≃* (Multiplicative M ⋊[splitDatumModuleMulAction C.carrier M] C.carrier) where
  toFun x := ⟨Multiplicative.ofAdd x.coefficient, x.base⟩
  invFun x := ⟨x.left.toAdd, x.right⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change x.coefficient + groupAlgebraModuleAction C.carrier M x.base y.coefficient + f 0 =
        x.coefficient + groupAlgebraModuleAction C.carrier M x.base y.coefficient
      rw [map_zero, add_zero]
    · rfl

@[simp] theorem oreSplitDatumExtensionEquiv_apply (f : U →ₗ[OreTowerGroupAlgebra C] M)
    (x : (oreSplitDatum C aToC U).Extension f) :
    oreSplitDatumExtensionEquiv C aToC f x = ⟨Multiplicative.ofAdd x.coefficient, x.base⟩ := rfl

@[simp] theorem oreSplitDatumExtensionEquiv_symm_apply (f : U →ₗ[OreTowerGroupAlgebra C] M)
    (x : Multiplicative M ⋊[splitDatumModuleMulAction C.carrier M] C.carrier) :
    (oreSplitDatumExtensionEquiv C aToC f).symm x = ⟨x.left.toAdd, x.right⟩ := rfl

@[simp] theorem oreSplitDatumExtensionEquiv_comp_sigma (f : U →ₗ[OreTowerGroupAlgebra C] M) :
    (oreSplitDatumExtensionEquiv C aToC f).toMonoidHom.comp ((oreSplitDatum C aToC U).extensionSigma f) =
      SemidirectProduct.inr.comp aToC := rfl

@[simp] theorem oreSplitDatumExtensionEquiv_symm_comp_sigma (f : U →ₗ[OreTowerGroupAlgebra C] M) :
    (oreSplitDatumExtensionEquiv C aToC f).symm.toMonoidHom.comp (SemidirectProduct.inr.comp aToC) =
      (oreSplitDatum C aToC U).extensionSigma f := rfl

end
end HZFormalization
