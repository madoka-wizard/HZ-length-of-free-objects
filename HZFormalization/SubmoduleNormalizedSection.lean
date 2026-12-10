import HZFormalization.TwistedFactorSet
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # A normalized transversal lying in a chosen supplementary submodule -/

namespace HZFormalization

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable (L K : Submodule R M) (hsum : L ⊔ K = ⊤)

include hsum in
theorem submodule_quotient_restricted_surjective : Function.Surjective (K.mkQ.comp L.subtype) := by
  intro y
  obtain ⟨m, rfl⟩ := K.mkQ_surjective y
  have hm : m ∈ L ⊔ K := by rw [hsum]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm
  refine ⟨⟨a, ha⟩, ?_⟩
  change K.mkQ a = K.mkQ (a + b)
  rw [map_add, show K.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero K).mpr hb, add_zero]

private noncomputable def submoduleRestrictedSection : NormalizedAddSection (K.mkQ.comp L.subtype).toAddMonoidHom :=
  NormalizedAddSection.ofSurjective _ (submodule_quotient_restricted_surjective L K hsum)

/-- Choose a normalized section of the quotient whose values lie in `L`. -/
noncomputable def submoduleNormalizedSection : NormalizedAddSection K.mkQ.toAddMonoidHom where
  lift y := (submoduleRestrictedSection L K hsum).lift y
  right_inv y := (submoduleRestrictedSection L K hsum).right_inv y
  zero := congrArg Subtype.val (submoduleRestrictedSection L K hsum).zero

theorem submoduleNormalizedSection_mem (y : M ⧸ K) : (submoduleNormalizedSection L K hsum).lift y ∈ L :=
  ((submoduleRestrictedSection L K hsum).lift y).property

end HZFormalization
