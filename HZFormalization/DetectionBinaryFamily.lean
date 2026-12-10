import HZFormalization.BalancedLocality
import HZFormalization.LocalCompletion
import HZFormalization.BinaryFilteredRecurrence

/-! # Binary recurrence solutions in the next residual -/

namespace HZFormalization

open BalancedSystem

variable {K : Type} [Group K]

/-- Equation (6.12) has a solution in a local group, and all of its values lie in the
first infinite lower central subgroup if the forcing element does. -/
theorem exists_binary_solution_mem_residual (hK : IsHZLocal K) (δ h : K)
    (hδ : δ ∈ lowerCentral K Ordinal.omega0.{0}) (ε : ℕ → Bool) :
    ∃ z : ℕ → K, (forcedConjugationRecurrence δ h ε).IsSolution z ∧
      ∀ i, z i ∈ lowerCentral K Ordinal.omega0.{0} := by
  obtain ⟨z, hz, _⟩ := hK.hasUniqueBalancedSolutions ℕ (forcedConjugationRecurrence δ h ε)
  refine ⟨z, hz, ?_⟩
  have hδ' : completionUnit K δ = 1 := MonoidHom.mem_ker.mp ((completionUnit_ker K).symm ▸ hδ)
  rw [← completionUnit_ker]
  exact hz.mem_ker_of_forcedConjugationRecurrence (completionUnit K) hδ'
    (lowerCentral_completion_omega0_eq_bot K)

variable {H M R : Type*} [Group H] [AddCommGroup M] [Ring R] [Module R M]

/-- The image of the binary recurrence in an invariant abelian subgroup satisfies the
linear recurrence with the action minus the identity. -/
theorem image_binary_solution_recurrence (φ : K →* H) (ι : Multiplicative M →* H)
    (hι : Function.Injective ι) (e : M ≃ₗ[R] M) (δ h : K) (v : M)
    (hδ : φ δ = ι (Multiplicative.ofAdd v))
    (hconj : ∀ m, φ h * ι (Multiplicative.ofAdd m) * (φ h)⁻¹ =
      ι (Multiplicative.ofAdd (e m)))
    (ε : ℕ → Bool) (z : ℕ → K) (y : ℕ → M)
    (hz : (forcedConjugationRecurrence δ h ε).IsSolution z)
    (hy : ∀ i, ι (Multiplicative.ofAdd (y i)) = φ (z i)) :
    ∀ i, y i = (ε i).toNat • v + (e.toLinearMap - LinearMap.id : M →ₗ[R] M) (y (i + 1)) := by
  intro i
  have hmap := congrArg φ ((isSolution_forcedConjugationRecurrence δ h ε z).mp hz i)
  have heq : φ (z i) = ι (Multiplicative.ofAdd v) ^ (ε i).toNat *
      (φ h * ι (Multiplicative.ofAdd (y (i + 1))) * (φ h)⁻¹) *
      (ι (Multiplicative.ofAdd (y (i + 1))))⁻¹ := by
    simpa only [map_mul, map_pow, map_inv, hδ, ← hy (i + 1), mul_assoc] using hmap
  rw [hconj] at heq
  have htag := (hy i).trans heq
  rw [← map_pow, ← map_inv, ← map_mul, ← map_mul] at htag
  have hcoord := congrArg Multiplicative.toAdd (hι htag)
  simpa only [toAdd_ofAdd, toAdd_mul, toAdd_inv, toAdd_pow, LinearMap.sub_apply,
    LinearEquiv.coe_coe, LinearMap.id_apply, sub_eq_add_neg, add_assoc] using hcoord

/-- Step 3 of Proposition 6.20. Given a local group, a forcing element in its nilpotent
residual, and the filtration conditions on the coefficient action, the image of the
residual contains an uncountable set of distinct coefficient values. -/
theorem exists_uncountable_binary_residual_images (hK : IsHZLocal K) (φ : K →* H)
    (ι : Multiplicative M →* H) (hι : Function.Injective ι) (e : M ≃ₗ[R] M)
    (δ h : K) (v : M) (hδmem : δ ∈ lowerCentral K Ordinal.omega0.{0})
    (hδ : φ δ = ι (Multiplicative.ofAdd v))
    (himage : ∀ q ∈ lowerCentral K Ordinal.omega0.{0}, φ q ∈ ι.range)
    (hconj : ∀ m, φ h * ι (Multiplicative.ofAdd m) * (φ h)⁻¹ =
      ι (Multiplicative.ofAdd (e m)))
    (P : ℕ → Submodule R M) (hzero : P 0 = ⊤)
    (hstep : ∀ n m, m ∈ P n → (e.toLinearMap - LinearMap.id : M →ₗ[R] M) m ∈ P (n + 1))
    (hstrict : ∀ n, ((e.toLinearMap - LinearMap.id : M →ₗ[R] M) ^ n) v ∉ P (n + 1)) :
    ∃ S : Set M, ¬ S.Countable ∧ ∀ m ∈ S,
      ∃ q ∈ lowerCentral K Ordinal.omega0.{0}, φ q = ι (Multiplicative.ofAdd m) := by
  classical
  choose z hz hzmem using fun ε => exists_binary_solution_mem_residual hK δ h hδmem ε
  choose y hy using fun ε i => himage (z ε i) (hzmem ε i)
  let x (ε : ℕ → Bool) (i : ℕ) : M := (y ε i).toAdd
  have hx ε i : ι (Multiplicative.ofAdd (x ε i)) = φ (z ε i) := hy ε i
  let T : M →ₗ[R] M := e.toLinearMap - LinearMap.id
  have hrec ε := image_binary_solution_recurrence φ ι hι e δ h v hδ hconj ε (z ε) (x ε) (hz ε) (hx ε)
  have hinj : Function.Injective (fun ε => x ε 0) :=
    binaryRecurrence_initial_injective T P hstep hzero v hstrict x hrec
  refine ⟨Set.range (fun ε => x ε 0), ?_, ?_⟩
  · letI : Uncountable (ℕ → Bool) := binarySequences_uncountable
    let f : (ℕ → Bool) → Set.range (fun ε => x ε 0) := fun ε => ⟨x ε 0, ε, rfl⟩
    have hf : Function.Injective f := fun ε ε' he => hinj (congrArg Subtype.val he)
    letI : Uncountable (Set.range (fun ε => x ε 0)) := hf.uncountable
    exact not_countable
  · rintro _ ⟨ε, rfl⟩
    exact ⟨z ε 0, hzmem ε 0, (hx ε 0).symm⟩

end HZFormalization
