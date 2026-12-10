import HZFormalization.CentralCocycle
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Order

/-! # Realizing alternating pairings on a free abelian group by a cocycle -/

universe u v w

namespace HZFormalization

open scoped commutatorElement

variable {X : Type u} {V : Type v} {M : Type w} [AddCommGroup V] [AddCommGroup M]

/-- The bilinear extension of a table of values on pairs of generators. -/
noncomputable def freeBilinear (c : X → X → M) : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ) →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ (fun i => Finsupp.linearCombination ℤ (c i))

@[simp] theorem freeBilinear_single (c : X → X → M) (i j : X) :
    freeBilinear c (Finsupp.single i 1) (Finsupp.single j 1) = c i j := by
  simp [freeBilinear, Finsupp.linearCombination_single]

private theorem freeIntLinearMap_ext {N : Type*} [AddCommGroup N]
    {f g : (X →₀ ℤ) →ₗ[ℤ] N} (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro i n
  have hn : Finsupp.single i n = n • Finsupp.single i (1 : ℤ) := by
    rw [Finsupp.smul_single, zsmul_eq_mul, mul_one]
    rfl
  rw [hn, map_smul, map_smul, h]

/-- A bilinear pairing on a free abelian group whose skew part is a specified
alternating pairing on the evaluations of the generators. -/
theorem exists_freeBilinear_skew (f : X → V) (b : V →ₗ[ℤ] V →ₗ[ℤ] M)
    (hdiag : ∀ x, b x x = 0) (hswap : ∀ x y, b y x = -b x y) :
    ∃ c : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ) →ₗ[ℤ] M,
      ∀ x y, c x y - c y x = b (Finsupp.linearCombination ℤ f x) (Finsupp.linearCombination ℤ f y) := by
  classical
  letI : LinearOrder X := IsWellOrder.linearOrder WellOrderingRel
  let table (i j : X) := if i < j then b (f i) (f j) else 0
  let c := freeBilinear table
  let l := Finsupp.linearCombination ℤ f
  have h : c - c.flip = b.compl₁₂ l l := by
    apply freeIntLinearMap_ext
    intro i
    apply freeIntLinearMap_ext
    intro j
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply, c, l,
      freeBilinear_single, Finsupp.linearCombination_single, one_smul]
    rcases lt_trichotomy i j with hij | rfl | hji
    · dsimp only [table]
      rw [if_pos hij, if_neg (not_lt_of_gt hij), sub_zero]
    · simp [table, hdiag]
    · dsimp only [table]
      rw [if_neg (not_lt_of_gt hji), if_pos hji, hswap (f i) (f j), sub_neg_eq_add, zero_add]
  exact ⟨c, fun x y => DFunLike.congr_fun (DFunLike.congr_fun h x) y⟩

/-- A bilinear map is a normalized two-cocycle on the additive group of its domain. -/
def bilinearCocycle (c : V →ₗ[ℤ] V →ₗ[ℤ] M) : CentralCocycle (Multiplicative V) M where
  value x y := c x.toAdd y.toAdd
  one_left y := by change c 0 y.toAdd = 0; rw [map_zero]; rfl
  one_right x := (c x.toAdd).map_zero
  cocycle x y z := by
    change c x.toAdd y.toAdd + c (x.toAdd + y.toAdd) z.toAdd =
      c y.toAdd z.toAdd + c x.toAdd (y.toAdd + z.toAdd)
    simp only [map_add, LinearMap.add_apply]
    abel

theorem bilinearCocycle_commutator (c : V →ₗ[ℤ] V →ₗ[ℤ] M)
    (x y : CocycleExtension (bilinearCocycle c)) :
    ⁅x, y⁆ = ⟨c x.base.toAdd y.base.toAdd - c y.base.toAdd x.base.toAdd, 1⟩ := by
  let z : CocycleExtension (bilinearCocycle c) := ⟨c x.base.toAdd y.base.toAdd - c y.base.toAdd x.base.toAdd, 1⟩
  have h : x * y = z * (y * x) := by
    apply CocycleExtension.ext
    · change x.central + y.central + c x.base.toAdd y.base.toAdd =
        z.central + (y.central + x.central + c y.base.toAdd x.base.toAdd) + c 0 (y.base * x.base).toAdd
      rw [map_zero, LinearMap.zero_apply, add_zero]
      dsimp only [z]
      abel
    · change x.base * y.base = 1 * (y.base * x.base)
      rw [one_mul, mul_comm]
  calc
    ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by simp [commutatorElement_def, mul_inv_rev, mul_assoc]
    _ = z := by rw [h, mul_inv_cancel_right]

end HZFormalization
