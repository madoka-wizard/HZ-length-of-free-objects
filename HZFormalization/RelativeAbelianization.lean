import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Coinvariants of a normal subgroup under ambient conjugation -/

universe u v

namespace HZFormalization

open scoped commutatorElement

variable {G : Type u} [Group G]

/-- The ambient commutator subgroup, viewed as a subgroup of the given normal subgroup. -/
def relativeCommutator (N : Subgroup G) : Subgroup N :=
  (⁅N, (⊤ : Subgroup G)⁆).comap N.subtype

instance relativeCommutator_normal (N : Subgroup G) [N.Normal] :
    (relativeCommutator N).Normal := by
  unfold relativeCommutator
  infer_instance

/-- The quotient of a normal subgroup by its commutators with the ambient group. -/
abbrev RelativeAbelianization (N : Subgroup G) [N.Normal] := N ⧸ relativeCommutator N

namespace RelativeAbelianization

variable (N : Subgroup G) [N.Normal]

/-- The quotient homomorphism from the normal subgroup. -/
def of : N →* RelativeAbelianization N := QuotientGroup.mk' _

theorem of_surjective : Function.Surjective (of N) := QuotientGroup.mk'_surjective _

theorem subsingleton_iff : Subsingleton (RelativeAbelianization N) ↔ ⁅N, (⊤ : Subgroup G)⁆ = N := by
  constructor
  · intro h
    apply le_antisymm (Subgroup.commutator_le_left N ⊤)
    intro x hx
    have hx' : of N ⟨x, hx⟩ = 1 := h.elim _ _
    exact (QuotientGroup.eq_one_iff (N := relativeCommutator N) (⟨x, hx⟩ : N)).mp hx'
  · intro h
    have eq_one (x : RelativeAbelianization N) : x = 1 := by
      obtain ⟨n, rfl⟩ := of_surjective N x
      apply (QuotientGroup.eq_one_iff n).mpr
      change n.val ∈ ⁅N, (⊤ : Subgroup G)⁆
      rw [h]
      exact n.property
    exact ⟨fun x y => (eq_one x).trans (eq_one y).symm⟩

instance : CommGroup (RelativeAbelianization N) where
  mul_comm x y := by
    obtain ⟨a, rfl⟩ := of_surjective N x
    obtain ⟨b, rfl⟩ := of_surjective N y
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.commutator_mem_commutator a.property (Subgroup.mem_top b.val)

/-- Ambient conjugation of an element of the normal subgroup. -/
def conjugate (g : G) (n : N) : N :=
  ⟨g * n.val * g⁻¹, ‹N.Normal›.conj_mem _ n.property g⟩

@[simp] theorem coe_conjugate (g : G) (n : N) :
    (conjugate N g n : G) = g * n.val * g⁻¹ := rfl

@[simp] theorem conjugate_one_left (n : N) : conjugate N 1 n = n := by
  apply Subtype.ext
  simp

@[simp] theorem conjugate_one_right (g : G) : conjugate N g 1 = 1 := by
  apply Subtype.ext
  simp

@[simp] theorem of_conjugate (g : G) (n : N) : of N (conjugate N g n) = of N n := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [div_eq_mul_inv]
  change g * n.val * g⁻¹ * n.val⁻¹ ∈ ⁅N, (⊤ : Subgroup G)⁆
  rw [Subgroup.commutator_comm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) n.property

variable {N}

/-- A homomorphism out of the normal subgroup factors through coinvariants if it is
invariant under ambient conjugation. -/
def lift {A : Type v} [Group A] (f : N →* A)
    (hf : ∀ (g : G) (n : N), f (conjugate N g n) = f n) : RelativeAbelianization N →* A :=
  QuotientGroup.lift _ f (by
    have hle : ⁅N, (⊤ : Subgroup G)⁆ ≤ f.ker.map N.subtype := by
      rw [Subgroup.commutator_comm]
      apply Subgroup.commutator_le.mpr
      intro g _ n hn
      let x : N := ⟨n, hn⟩
      refine ⟨conjugate N g x * x⁻¹, ?_, rfl⟩
      change f (conjugate N g x * x⁻¹) = 1
      rw [map_mul, hf, map_inv, mul_inv_cancel]
    rw [relativeCommutator, ← Subgroup.comap_map_eq_self_of_injective N.subtype_injective f.ker]
    exact Subgroup.comap_mono hle)

@[simp] theorem lift_of {A : Type v} [Group A] (f : N →* A) (hf) (n : N) :
    lift f hf (of N n) = f n := rfl

variable {G' : Type v} [Group G'] {N' : Subgroup G'} [N'.Normal]

/-- Restriction of an ambient homomorphism that carries one normal subgroup into another. -/
def subgroupMap (a : G →* G') (ha : N ≤ N'.comap a) : N →* N' :=
  (a.comp N.subtype).codRestrict N' fun n => ha n.property

omit [N.Normal] [N'.Normal] in
@[simp] theorem coe_subgroupMap (a : G →* G') (ha : N ≤ N'.comap a) (n : N) :
    (subgroupMap a ha n : G') = a n.val := rfl

/-- The map of relative abelianizations induced by an ambient homomorphism. -/
def map (a : G →* G') (ha : N ≤ N'.comap a) : RelativeAbelianization N →* RelativeAbelianization N' :=
  lift ((of N').comp (subgroupMap a ha)) fun g n => by
    have h : subgroupMap a ha (conjugate N g n) = conjugate N' (a g) (subgroupMap a ha n) := by
      apply Subtype.ext
      simp [map_mul]
    change of N' (subgroupMap a ha (conjugate N g n)) = _
    rw [h, of_conjugate]
    rfl

@[simp] theorem map_of (a : G →* G') (ha : N ≤ N'.comap a) (n : N) :
    map a ha (of N n) = of N' (subgroupMap a ha n) := rfl

end RelativeAbelianization

end HZFormalization
