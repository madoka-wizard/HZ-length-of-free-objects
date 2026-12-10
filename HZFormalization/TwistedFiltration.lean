import HZFormalization.OreTowerDatum
import HZFormalization.AdicModuleLimit
import HZFormalization.ZetaDepth

/-! # Coefficient extensions along descending module filtrations -/

namespace HZFormalization
namespace TwistedFiltration

noncomputable section

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {C : OreTowerStage} {A H U M : Type*} [Group A] [Group H] [AddCommGroup U] [AddCommGroup M]
  [Module (OreTowerGroupAlgebra C) U] [Module (OreTowerGroupAlgebra C) M]
  {aToC : A →* C.carrier}
  (D : OreTowerDatum C aToC H U) (f : U →ₗ[OreTowerGroupAlgebra C] M)
  (F : ℕ → Submodule (OreTowerGroupAlgebra C) M) (hF : Antitone F)

local notation "S" => OreTowerGroupAlgebra C
local notation "X" n => OreTowerDatum.Extension D (LinearMap.comp (Submodule.mkQ (F n)) f)

/-- The input coefficient map followed by all truncations. -/
def completedCoefficient : U →ₗ[S] moduleFiltrationLimit F hF where
  toFun u := moduleFiltrationLimitUnit F hF (f u)
  map_add' x y := by simp only [map_add]
  map_smul' a x := by simp only [map_smul, RingHom.id_apply]

local notation "Y" => OreTowerDatum.Extension D (M := moduleFiltrationLimit F hF) (completedCoefficient f F hF)

/-- The transition on twisted extensions induced by the quotient of coefficients. -/
def transition : SequentialGroupLimit.Transition (fun n => X n) := fun _ _ h =>
  TwistedExtension.mapCoefficients (Submodule.factor (hF h)).toAddMonoidHom
    (fun g m => D.coefficientAction_linear (Submodule.factor (hF h)) g m)
    (fun a b => Submodule.factor_mk (hF h) (f (D.cocycle.value a b)))

theorem transition_id (i : ℕ) (x : X i) : transition D f F hF (le_refl i) x = x := by
  apply TwistedExtension.ext
  · change Submodule.factor (hF (le_refl i)) x.coefficient = x.coefficient
    obtain ⟨m, hm⟩ := (F i).mkQ_surjective x.coefficient
    rw [← hm, Submodule.factor_mk]
  · rfl

theorem transition_comp (i j k : ℕ) (h : i ≤ j) (h' : j ≤ k) (x : X k) :
    transition D f F hF h (transition D f F hF h' x) = transition D f F hF (h.trans h') x := by
  apply TwistedExtension.ext
  · exact Submodule.factor_comp_apply (hF h') (hF h) x.coefficient
  · rfl

theorem transition_sigma (i j : ℕ) (h : i ≤ j) :
    (transition D f F hF h).comp (D.extensionSigma ((F j).mkQ.comp f)) = D.extensionSigma ((F i).mkQ.comp f) := by
  apply MonoidHom.ext
  intro a
  apply TwistedExtension.ext
  · exact map_zero (Submodule.factor (hF h))
  · rfl

theorem transition_surjective (i j : ℕ) (h : i ≤ j) : Function.Surjective (transition D f F hF h) :=
  TwistedExtension.mapCoefficients_surjective (Submodule.factor (hF h)).toAddMonoidHom _ _
    (Submodule.factor_surjective (hF h))

theorem transition_central (n : ℕ)
    (hfix : ∀ (b : C.carrier) (m : M), m ∈ F n → MonoidAlgebra.of ℚ C.carrier b • m - m ∈ F (n + 1)) :
    (transition D f F hF (Nat.le_succ n)).ker ≤ Subgroup.center (X (n + 1)) := by
  apply TwistedExtension.mapCoefficients_ker_le_center
  intro h y hy
  obtain ⟨m, rfl⟩ := (F (n + 1)).mkQ_surjective y
  have hm : m ∈ F n := by
    change Submodule.factor (hF (Nat.le_succ n)) ((F (n + 1)).mkQ m) = 0 at hy
    rw [Submodule.factor_mk] at hy
    exact (Submodule.Quotient.mk_eq_zero (F n)).mp hy
  change MonoidAlgebra.of ℚ C.carrier (D.rho h) • (F (n + 1)).mkQ m = (F (n + 1)).mkQ m
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero (F (n + 1))).mpr (hfix (D.rho h) m hm)

/-- The linear coordinate of the module filtration limit. -/
def moduleCoordinate (n : ℕ) : moduleFiltrationLimit F hF →ₗ[S] M ⧸ F n :=
  (LinearMap.proj n).comp (moduleFiltrationLimit F hF).subtype

/-- The coordinate homomorphism of the completed twisted extension. -/
def coordinate (n : ℕ) : Y →* X n :=
  TwistedExtension.mapCoefficients (moduleCoordinate F hF n).toAddMonoidHom
    (fun g m => D.coefficientAction_linear (moduleCoordinate F hF n) g m)
    (fun _ _ => rfl)

theorem coordinate_transition (i j : ℕ) (h : i ≤ j) :
    (transition D f F hF h).comp (coordinate D f F hF j) = coordinate D f F hF i := by
  apply MonoidHom.ext
  intro x
  apply TwistedExtension.ext
  · exact x.coefficient.property i j h
  · rfl

/-- The coefficient extension of the module limit maps to the limit of the coefficient extensions. -/
def limitMap : Y →* SequentialGroupLimit.Limit (transition D f F hF) :=
  SequentialGroupLimit.assemble (transition D f F hF) (coordinate D f F hF) (coordinate_transition D f F hF)

/-- Twisted extensions with a fixed base commute with this inverse limit of coefficient modules. -/
def limitEquiv : Y ≃* SequentialGroupLimit.Limit (transition D f F hF) :=
  MulEquiv.ofBijective (limitMap D f F hF) (by
    constructor
    · intro x y h
      apply TwistedExtension.ext
      · apply Subtype.ext
        funext n
        exact congrArg (fun z => (z.val n).coefficient) h
      · exact congrArg (fun z => (z.val 0).base) h
    · intro y
      let m : moduleFiltrationLimit F hF := ⟨fun i => (y.val i).coefficient, fun i j h =>
        congrArg TwistedExtension.coefficient (y.property i j h)⟩
      refine ⟨⟨m, (y.val 0).base⟩, Subtype.ext (funext fun i => TwistedExtension.ext rfl ?_)⟩
      exact (congrArg TwistedExtension.base (y.property 0 i (Nat.zero_le i))).symm)

theorem limitEquiv_comp_sigma :
    (limitEquiv D f F hF).toMonoidHom.comp
      (D.extensionSigma (M := moduleFiltrationLimit F hF) (completedCoefficient f F hF)) =
      SequentialGroupLimit.assemble (transition D f F hF) (fun n => D.extensionSigma ((F n).mkQ.comp f))
        (transition_sigma D f F hF) := by
  apply MonoidHom.ext
  intro a
  apply Subtype.ext
  funext n
  exact TwistedExtension.ext (map_zero (moduleCoordinate F hF n)) rfl

theorem projection_comp_limitEquiv_symm (n : ℕ) :
    (D.extensionProjection (M := moduleFiltrationLimit F hF) (completedCoefficient f F hF)).comp
      (limitEquiv D f F hF).symm.toMonoidHom =
      (D.extensionProjection ((F n).mkQ.comp f)).comp (SequentialGroupLimit.proj (transition D f F hF) n) := by
  apply MonoidHom.ext
  intro x
  exact congrArg (fun z => (z.val n).base) ((limitEquiv D f F hF).apply_symm_apply x)

end
end TwistedFiltration
end HZFormalization
