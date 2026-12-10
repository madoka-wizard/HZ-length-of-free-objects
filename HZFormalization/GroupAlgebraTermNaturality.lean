import HZFormalization.GroupAlgebraFirstTerm
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! # Functoriality of first terms in the coefficient division ring -/

namespace HZFormalization

noncomputable section

variable {G D E : Type*} [Group G] [DivisionRing D] [DivisionRing E]

/-- Transport a first term along a map of coefficient division rings. -/
def firstTermMap (f : D →+* E) : WithZero (G × Dˣ) →*₀ WithZero (G × Eˣ) :=
  WithZero.map' ((MonoidHom.id G).prodMap (Units.map f.toMonoidHom))

@[simp] theorem firstTermMap_coe (f : D →+* E) (g : G) (a : Dˣ) :
    firstTermMap (G := G) f ((g, a) : G × Dˣ) = ((g, Units.map f.toMonoidHom a) : G × Eˣ) := rfl

variable [LinearOrder G]

theorem GroupAlgebraHasFirstTerm.mapRingHom {r : MonoidAlgebra D G} {g : G} {a : D}
    (h : GroupAlgebraHasFirstTerm r g a) (f : D →+* E) :
    GroupAlgebraHasFirstTerm (MonoidAlgebra.mapRingHom G f r) g (f a) := by
  refine ⟨?_, (map_ne_zero f).mpr h.2.1, fun j hj => ?_⟩
  · rw [MonoidAlgebra.mapRingHom_apply, h.1]
  · rw [MonoidAlgebra.mapRingHom_apply, h.2.2 j hj, map_zero]

variable [MulLeftStrictMono G] [MulRightStrictMono G]

theorem groupAlgebraFirstTerm_mapRingHom (f : D →+* E) (r : MonoidAlgebra D G) :
    groupAlgebraFirstTerm (MonoidAlgebra.mapRingHom G f r) = firstTermMap (G := G) f (groupAlgebraFirstTerm r) := by
  by_cases hr : r = 0
  · simp only [hr, map_zero]
  · have h := GroupAlgebraHasFirstTerm.of_min_support r (Finsupp.support_nonempty_iff.mpr hr)
    rw [groupAlgebraFirstTerm_eq (h.mapRingHom f), groupAlgebraFirstTerm_eq h, firstTermMap_coe]
    exact congrArg (fun x : G × Eˣ => (x : WithZero (G × Eˣ))) (Prod.ext rfl (Units.ext rfl))

end
end HZFormalization
