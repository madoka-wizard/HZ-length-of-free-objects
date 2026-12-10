import HZFormalization.DetectionBinaryFamily
import HZFormalization.DetectionSurfaceDefect
import HZFormalization.IteratedResidualLocality

/-! # Binary detection in the iterated residual tower -/

namespace HZFormalization

open scoped Ordinal

noncomputable section

variable {E V M B : Type} [Group E] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup M] [Module ℚ M] [Group B]

/-- The coefficient action of a shift, viewed as a rational linear automorphism. -/
def detectionCoefficientAction (β : B →* MulAut (Multiplicative M)) (b : B) : M ≃ₗ[ℚ] M :=
  let f : M ≃+ M :=
    { toFun := actionAdd β b
      invFun := actionAdd β b⁻¹
      left_inv := fun m => by rw [← actionAdd_mul, inv_mul_cancel, actionAdd_one]
      right_inv := fun m => by rw [← actionAdd_mul, mul_inv_cancel, actionAdd_one]
      map_add' := actionAdd_add β b }
  { f with map_smul' := map_rat_smul f }

variable (α : B →* MulAut (Multiplicative V)) (β : B →* MulAut (Multiplicative M))
variable (j : (⋀[ℚ]^2 V) →ₗ[ℚ] M) (hc : BilinearCocycleEquivariant α β (detectionHalfPairing j))

local notation "proj" => bilinearSemidirectProjection α β (detectionHalfPairing j) hc
local notation "incl" => bilinearSemidirectKernel α β (detectionHalfPairing j) hc

/-- Step 3 of Proposition 6.20 for the detection extension. The coefficient module,
the lifted homomorphism, and the two consecutive-filtration conditions are explicit inputs. -/
theorem exists_uncountable_detection_coefficients (hE : IsHZLocal E) (k : ℕ)
    (Ξ : E →* DetectionExtension α β j hc)
    (hdepth : lowerCentral E (ω ^ (↑(k + 1) : Ordinal.{0})) ≤ ((proj).comp Ξ).ker)
    (δ : E) (hδ : δ ∈ iteratedResidual E (k + 1)) (h : iteratedResidual E k)
    (P : ℕ → Submodule ℚ M) (hzero : P 0 = ⊤)
    (hstep : ∀ n m, m ∈ P n → actionAdd β (Ξ (h : E)).right m - m ∈ P (n + 1))
    (hstrict : ∀ n, (((detectionCoefficientAction β (Ξ (h : E)).right).toLinearMap - LinearMap.id :
      Module.End ℚ M) ^ n)
      (Ξ δ).left.central ∉ P (n + 1)) :
    ∃ S : Set M, ¬ S.Countable ∧ ∀ m ∈ S, ∃ q ∈ iteratedResidual E (k + 1),
      Ξ q = incl (Multiplicative.ofAdd m) := by
  let Q := iteratedResidual E k
  let f := Ξ.comp Q.subtype
  let δ₀ : Q := ⟨δ, iteratedResidual_succ_le k hδ⟩
  have hδ₀ : δ₀ ∈ lowerCentral Q Ordinal.omega0.{0} := (mem_iteratedResidual_succ_iff k δ₀).mp hδ
  have hkill (q : Q) (hq : q ∈ lowerCentral Q Ordinal.omega0.{0}) : proj (f q) = 1 :=
    MonoidHom.mem_ker.mp (hdepth ((iteratedResidual_bounds E (k + 1)).1
      ((mem_iteratedResidual_succ_iff k q).mpr hq)))
  have hcoeff (q : Q) (hq : q ∈ lowerCentral Q Ordinal.omega0.{0}) :
      f q = incl (Multiplicative.ofAdd (f q).left.central) :=
    (bilinearSemidirectProjection_eq_one_iff α β (detectionHalfPairing j) hc (f q)).mp (hkill q hq)
  let e := detectionCoefficientAction β (Ξ (h : E)).right
  have hconj (m : M) :
      f h * incl (Multiplicative.ofAdd m) * (f h)⁻¹ = incl (Multiplicative.ofAdd (e m)) :=
    bilinearSemidirect_conj_kernel α β (detectionHalfPairing j) hc _ _
  obtain ⟨S, hS, hval⟩ := exists_uncountable_binary_residual_images (hE.iteratedResidual k) f incl
    (bilinearSemidirectKernel_injective α β (detectionHalfPairing j) hc) e δ₀ h (Ξ δ).left.central
    hδ₀ (hcoeff δ₀ hδ₀) (fun q hq => ⟨_, (hcoeff q hq).symm⟩) hconj P hzero hstep hstrict
  refine ⟨S, hS, fun m hm => ?_⟩
  obtain ⟨q, hq, hqm⟩ := hval m hm
  exact ⟨q, (mem_iteratedResidual_succ_iff k q).mpr hq, hqm⟩

end
end HZFormalization
