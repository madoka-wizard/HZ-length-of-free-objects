import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Small product sets and common multiples in a group algebra -/

namespace HZFormalization

open scoped Pointwise

variable {K C : Type*} [Field K] [Group C]

/-- A left order already suffices for the group algebra over a field to be a domain.
Mathlib obtains unique products from the ordered cancellative multiplication. -/
theorem groupAlgebra_isDomain_of_left_order [LinearOrder C] [MulLeftStrictMono C] :
    IsDomain (MonoidAlgebra K C) := inferInstance

variable [DecidableEq C]

/-- Every finite set of left multipliers admits a finite set with a small product. -/
def HasSmallLeftProducts (C : Type*) [Group C] [DecidableEq C] : Prop :=
  ∀ T : Finset C, ∃ S : Finset C, S.Nonempty ∧ (T * S).card < 2 * S.card

omit [Group C] [DecidableEq C] in
theorem groupAlgebra_supported_finrank (S : Finset C) :
    Module.finrank K (MonoidAlgebra.supported K K (S : Set C)) = S.card := by
  rw [(MonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) (S : Set C)).finrank_eq, Module.finrank_finsupp_self]
  exact Fintype.card_of_finset' S (fun _ => Iff.rfl)

/-- The finite-support dimension argument of (F2). If both input supports lie in
`T`, a product set smaller than twice `S` supplies a common right multiple. -/
theorem exists_groupAlgebra_common_right_multiple_of_small_product [NoZeroDivisors (MonoidAlgebra K C)]
    {x y : MonoidAlgebra K C} (hx : x ≠ 0) (hy : y ≠ 0) (T S : Finset C)
    (hxT : x.support ⊆ T) (hyT : y.support ⊆ T) (hsmall : (T * S).card < 2 * S.card) :
    ∃ u v : MonoidAlgebra K C, u ≠ 0 ∧ v ≠ 0 ∧ x * u = y * v := by
  let A := MonoidAlgebra K C
  let W := MonoidAlgebra.supported K K (S : Set C)
  let U := MonoidAlgebra.supported K K ((T * S : Finset C) : Set C)
  letI : Module.Finite K W := Module.Finite.equiv
    (MonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) (S : Set C)).symm
  letI : Module.Finite K U := Module.Finite.equiv
    (MonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) ((T * S : Finset C) : Set C)).symm
  let Lx : W × W →ₗ[K] A := ((LinearMap.mul K A) x).comp (W.subtype.comp (LinearMap.fst K W W))
  let Ly : W × W →ₗ[K] A := ((LinearMap.mul K A) y).comp (W.subtype.comp (LinearMap.snd K W W))
  have hmul {a : A} (ha : a.support ⊆ T) (u : W) : a * (u : A) ∈ U := by
    apply MonoidAlgebra.mem_supported.mpr
    exact Finset.coe_subset.mpr ((MonoidAlgebra.support_mul _ _).trans
      (Finset.mul_subset_mul ha (Finset.coe_subset.mp (MonoidAlgebra.mem_supported.mp u.property))))
  let f : W × W →ₗ[K] U := (Lx - Ly).codRestrict U (fun p => U.sub_mem (hmul hxT p.1) (hmul hyT p.2))
  have hni : ¬ Function.Injective f := by
    intro hf
    have h := LinearMap.finrank_le_finrank_of_injective hf
    change Module.finrank K (W × W) ≤ Module.finrank K U at h
    rw [Module.finrank_prod] at h
    change Module.finrank K (MonoidAlgebra.supported K K (S : Set C)) +
        Module.finrank K (MonoidAlgebra.supported K K (S : Set C)) ≤
      Module.finrank K (MonoidAlgebra.supported K K ((T * S : Finset C) : Set C)) at h
    rw [groupAlgebra_supported_finrank, groupAlgebra_supported_finrank] at h
    omega
  obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.mp hni
  let d := p - q
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hf : f d = 0 := by
    rw [show d = p - q from rfl, map_sub]
    exact sub_eq_zero.mpr hpq
  have hrel : x * (d.1 : A) = y * (d.2 : A) :=
    sub_eq_zero.mp (congrArg Subtype.val hf)
  refine ⟨d.1, d.2, ?_, ?_, hrel⟩
  · intro hu
    have hv : (d.2 : A) = 0 :=
      (mul_eq_zero.mp (by simpa only [hu, mul_zero] using hrel.symm)).resolve_left hy
    exact hd (Prod.ext (Subtype.ext hu) (Subtype.ext hv))
  · intro hv
    have hu : (d.1 : A) = 0 :=
      (mul_eq_zero.mp (by simpa only [hv, mul_zero] using hrel)).resolve_left hx
    exact hd (Prod.ext (Subtype.ext hu) (Subtype.ext hv))

/-- Small left product sets yield nonzero common right multiples for every pair of
nonzero elements of the group algebra. -/
theorem exists_groupAlgebra_common_right_multiple [NoZeroDivisors (MonoidAlgebra K C)]
    (hC : HasSmallLeftProducts C) {x y : MonoidAlgebra K C} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ u v : MonoidAlgebra K C, u ≠ 0 ∧ v ≠ 0 ∧ x * u = y * v := by
  obtain ⟨S, _, hS⟩ := hC (x.support ∪ y.support)
  exact exists_groupAlgebra_common_right_multiple_of_small_product hx hy _ S
    Finset.subset_union_left Finset.subset_union_right hS

end HZFormalization
