import HZFormalization.OreCoordinateMaps
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Finset.NoncommProd

/-! # Tensor products embedded as disjoint fraction coordinates -/

namespace HZFormalization

open scoped TensorProduct nonZeroDivisors
open OreLocalization Module

noncomputable section

set_option maxHeartbeats 450000

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G] [OreSet (MonoidAlgebra ℚ G)⁰]

attribute [local instance] groupPowerOreSet

local notation "S" => MonoidAlgebra ℚ G
local notation "D" => GroupAlgebraOreDivisionRing G
local notation "F" n => GroupPowerFraction G (Fin n)

/-- The rational numerator embedding as an algebra homomorphism. -/
def rationalOreNumeratorAlgHom : S →ₐ[ℚ] D :=
  { oreFractionNumerator S with commutes' := (oreFractionNumerator S).map_rat_algebraMap }

/-- Multiplying the distinct-coordinate images, in coordinate order, is multilinear. -/
def coordinateFractionMultilinear (d : ℕ) : MultilinearMap ℚ (fun _ : Fin d => D) (F d) :=
  (MultilinearMap.mkPiAlgebraFin ℚ d (F d)).compLinearMap
    (fun i => (groupPowerFractionPointAlgHom G i).toLinearMap)

theorem coordinateFractionMultilinear_noncommProd (d : ℕ) (x : Fin d → D) :
    coordinateFractionMultilinear G d x =
      Finset.univ.noncommProd (fun i => groupPowerFractionPointMap G i (x i))
        (fun i _ j _ h => commute_groupPowerFractionPointMap_of_ne G h (x i) (x j)) := by
  simp only [coordinateFractionMultilinear, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, AlgHom.toLinearMap_apply, List.ofFn_eq_map]
  symm
  convert Finset.noncommProd_toFinset (List.finRange d)
    (fun i => groupPowerFractionPointMap G i (x i))
    (fun i _ j _ h => commute_groupPowerFractionPointMap_of_ne G h (x i) (x j)) (List.nodup_finRange d) using 2
  simp

/-- The algebra map multiplying a tensor of Ore fractions in its separate coordinates. -/
def coordinateFractionTensor (d : ℕ) : (⨂[ℚ] _ : Fin d, D) →ₐ[ℚ] F d :=
  PiTensorProduct.liftAlgHom (coordinateFractionMultilinear G d)
    (by simp [coordinateFractionMultilinear, MultilinearMap.mkPiAlgebraFin_apply])
    (by
      intro x y
      simp only [coordinateFractionMultilinear_noncommProd]
      let f (i : Fin d) := groupPowerFractionPointMap G i (x i)
      let g (i : Fin d) := groupPowerFractionPointMap G i (y i)
      have hf : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise fun i j => Commute (f i) (f j) :=
        fun i _ j _ h => commute_groupPowerFractionPointMap_of_ne G h (x i) (x j)
      have hg : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise fun i j => Commute (g i) (g j) :=
        fun i _ j _ h => commute_groupPowerFractionPointMap_of_ne G h (y i) (y j)
      have hgf : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise fun i j => Commute (g i) (f j) :=
        fun i _ j _ h => commute_groupPowerFractionPointMap_of_ne G h (y i) (x j)
      refine (Finset.noncommProd_congr rfl (fun i _ => ?_) _).trans
        (Finset.noncommProd_mul_distrib f g hf hg hgf)
      exact map_mul (groupPowerFractionPointMap G i) (x i) (y i))

theorem coordinateFractionTensor_tprod (d : ℕ) (x : Fin d → D) :
    coordinateFractionTensor G d (PiTensorProduct.tprod ℚ x) = coordinateFractionMultilinear G d x :=
  PiTensorProduct.lift.tprod x

/-- Embed each tensor factor by the numerator map. -/
def coordinateNumeratorTensorMap (d : ℕ) : (⨂[ℚ] _ : Fin d, S) →ₐ[ℚ] ⨂[ℚ] _ : Fin d, D :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.tprod ℚ).compLinearMap (fun _ => (rationalOreNumeratorAlgHom G).toLinearMap))
    (by simp only [MultilinearMap.compLinearMap_apply, AlgHom.toLinearMap_apply, Pi.one_apply, map_one]; rfl)
    (by
      intro x y
      simp only [MultilinearMap.compLinearMap_apply, AlgHom.toLinearMap_apply,
        Pi.mul_apply, map_mul, PiTensorProduct.tprod_mul_tprod]
      rfl)

omit [IsSolvable G] [UniqueProds G] in
@[simp] theorem coordinateNumeratorTensorMap_tprod (d : ℕ) (x : Fin d → S) :
    coordinateNumeratorTensorMap G d (PiTensorProduct.tprod ℚ x) =
      PiTensorProduct.tprod ℚ (fun i => rationalOreNumeratorAlgHom G (x i)) :=
  PiTensorProduct.lift.tprod x

/-- The standard bases identify the tensor of numerator rings with the numerator group algebra. -/
def coordinateNumeratorTensorEquiv (d : ℕ) :
    (⨂[ℚ] _ : Fin d, S) ≃ₗ[ℚ] MonoidAlgebra ℚ (Fin d → G) :=
  (Basis.piTensorProduct (fun _ : Fin d => MonoidAlgebra.basis G ℚ)).equiv
    (MonoidAlgebra.basis (Fin d → G) ℚ) (Equiv.refl _)

theorem coordinateFractionTensor_numerator (d : ℕ) (z : ⨂[ℚ] _ : Fin d, S) :
    coordinateFractionTensor G d (coordinateNumeratorTensorMap G d z) =
      oreFractionNumerator _ (coordinateNumeratorTensorEquiv G d z) := by
  let B := Basis.piTensorProduct (fun _ : Fin d => MonoidAlgebra.basis G ℚ)
  let N : MonoidAlgebra ℚ (Fin d → G) →ₐ[ℚ] F d := rationalOreNumeratorAlgHom (Fin d → G)
  have h : (coordinateFractionTensor G d).toLinearMap.comp (coordinateNumeratorTensorMap G d).toLinearMap =
      N.toLinearMap.comp (coordinateNumeratorTensorEquiv G d).toLinearMap := by
    apply B.ext
    intro x
    change coordinateFractionTensor G d (coordinateNumeratorTensorMap G d (B x)) =
      N (coordinateNumeratorTensorEquiv G d (B x))
    have hB : coordinateNumeratorTensorEquiv G d (B x) = MonoidAlgebra.single x 1 :=
      Basis.equiv_apply B x (MonoidAlgebra.basis (Fin d → G) ℚ) (Equiv.refl _)
    have hT : B x = PiTensorProduct.tprod ℚ (fun i => MonoidAlgebra.basis G ℚ (x i)) :=
      Basis.piTensorProduct_apply (fun _ : Fin d => MonoidAlgebra.basis G ℚ) x
    rw [hB, hT,
      coordinateNumeratorTensorMap_tprod, coordinateFractionTensor_tprod,
      coordinateFractionMultilinear_noncommProd]
    let U := (Units.coeHom (F d)).comp (groupAlgebraOreUnit (Fin d → G))
    change _ = U x
    have hu := (congrArg U (Finset.noncommProd_mulSingle x)).symm.trans
      (Finset.map_noncommProd Finset.univ (fun i => Pi.mulSingle i (x i)) _ U)
    rw [hu]
    apply Finset.noncommProd_congr rfl
    intro i _
    exact congrArg Units.val (groupPowerFractionPointMap_unit G i (x i))
  exact DFunLike.congr_fun h z

end
end HZFormalization
