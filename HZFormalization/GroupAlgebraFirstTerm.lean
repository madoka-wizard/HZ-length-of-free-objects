import HZFormalization.GroupAlgebraLeadingCone
import HZFormalization.OreLeadingTerm

/-! # The first coefficient of a group-algebra polynomial over a division ring -/

namespace HZFormalization

open scoped Pointwise

noncomputable section

variable {G D : Type*} [LinearOrder G] [DivisionRing D]

/-- The first support position and its nonzero coefficient. -/
def GroupAlgebraHasFirstTerm (r : MonoidAlgebra D G) (g : G) (a : D) : Prop :=
  r g = a ∧ a ≠ 0 ∧ ∀ h < g, r h = 0

namespace GroupAlgebraHasFirstTerm

theorem of_min_support (r : MonoidAlgebra D G) (hr : r.support.Nonempty) :
    GroupAlgebraHasFirstTerm r (r.support.min' hr) (r (r.support.min' hr)) :=
  ⟨rfl, Finsupp.mem_support_iff.mp (Finset.min'_mem _ _), fun g hg =>
    (Finsupp.notMem_support_iff (f := r) (a := g)).mp fun h => hg.not_ge (Finset.min'_le _ _ h)⟩

theorem mem_support {r : MonoidAlgebra D G} {g : G} {a : D} (h : GroupAlgebraHasFirstTerm r g a) :
    g ∈ r.support := Finsupp.mem_support_iff.mpr (h.1 ▸ h.2.1)

theorem le_of_mem_support {r : MonoidAlgebra D G} {g : G} {a : D}
    (h : GroupAlgebraHasFirstTerm r g a) {x : G} (hx : x ∈ r.support) : g ≤ x :=
  le_of_not_gt fun hlt => (Finsupp.mem_support_iff.mp hx) (h.2.2 x hlt)

theorem min_support_eq {r : MonoidAlgebra D G} {g : G} {a : D}
    (h : GroupAlgebraHasFirstTerm r g a) (hr : r.support.Nonempty) : r.support.min' hr = g :=
  (Finset.min'_le _ _ h.mem_support).antisymm (h.le_of_mem_support (Finset.min'_mem _ _))

theorem add_of_lt {r s : MonoidAlgebra D G} {g h : G} {a b : D}
    (hr : GroupAlgebraHasFirstTerm r g a) (hs : GroupAlgebraHasFirstTerm s h b) (hlt : g < h) :
    GroupAlgebraHasFirstTerm (r + s) g a := by
  refine ⟨?_, hr.2.1, fun x hx => ?_⟩
  · change r g + s g = a
    rw [hr.1, hs.2.2 g hlt, add_zero]
  · change r x + s x = 0
    rw [hr.2.2 x hx, hs.2.2 x (hx.trans hlt), add_zero]

variable [Group G] [MulLeftStrictMono G] [MulRightStrictMono G]

theorem mul {r s : MonoidAlgebra D G} {g h : G} {a b : D}
    (hr : GroupAlgebraHasFirstTerm r g a) (hs : GroupAlgebraHasFirstTerm s h b) :
    GroupAlgebraHasFirstTerm (r * s) (g * h) (a * b) := by
  classical
  have leftMono (a : G) : Monotone (fun b : G => a * b) :=
    (show StrictMono (fun b : G => a * b) from fun _ _ h => mul_lt_mul_right h a).monotone
  have rightMono (b : G) : Monotone (fun a : G => a * b) :=
    (show StrictMono (fun a : G => a * b) from fun _ _ h => mul_lt_mul_left h b).monotone
  have hunique : UniqueMul r.support s.support g h := by
    intro x y hx hy hxy
    have hg := hr.le_of_mem_support hx
    have hh := hs.le_of_mem_support hy
    refine ⟨hg.antisymm' (le_of_not_gt fun hlt => ?_), hh.antisymm' (le_of_not_gt fun hlt => ?_)⟩
    · exact ((mul_lt_mul_left hlt h).trans_le (leftMono x hh)).ne hxy.symm
    · exact ((rightMono h hg).trans_lt (mul_lt_mul_right hlt x)).ne hxy.symm
  refine ⟨?_, mul_ne_zero hr.2.1 hs.2.1, fun j hj => ?_⟩
  · rw [MonoidAlgebra.mul_apply_mul_eq_mul_of_uniqueMul hunique, hr.1, hs.1]
  · by_contra hj0
    have hjSupp := MonoidAlgebra.support_mul r s (Finsupp.mem_support_iff.mpr hj0)
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hjSupp
    exact hj.not_ge ((rightMono h (hr.le_of_mem_support hx)).trans
      (leftMono x (hs.le_of_mem_support hy)))

end GroupAlgebraHasFirstTerm

private def groupAlgebraFirstTermValue (r : MonoidAlgebra D G) : WithZero (G × Dˣ) := by
  classical
  exact if hr : r.support.Nonempty then
    ((r.support.min' hr, Units.mk0 _ (GroupAlgebraHasFirstTerm.of_min_support r hr).2.1) : G × Dˣ)
    else 0

private theorem groupAlgebraFirstTermValue_eq {r : MonoidAlgebra D G} {g : G} {a : D}
    (h : GroupAlgebraHasFirstTerm r g a) :
    groupAlgebraFirstTermValue r = ((g, Units.mk0 a h.2.1) : G × Dˣ) := by
  classical
  unfold groupAlgebraFirstTermValue
  have hr : r.support.Nonempty := ⟨g, h.mem_support⟩
  rw [dif_pos hr]
  congr 1
  exact Prod.ext (h.min_support_eq hr) (Units.ext ((congrArg r (h.min_support_eq hr)).trans h.1))

private theorem groupAlgebraFirstTermValue_zero :
    groupAlgebraFirstTermValue (0 : MonoidAlgebra D G) = 0 := by
  classical
  unfold groupAlgebraFirstTermValue
  exact dif_neg (fun h => (Finsupp.support_nonempty_iff.mp h) rfl)

variable [Group G] [MulLeftStrictMono G] [MulRightStrictMono G]

/-- The first-term map records the support position and its coefficient as a unit. -/
def groupAlgebraFirstTerm : MonoidAlgebra D G →*₀ WithZero (G × Dˣ) where
  toFun := groupAlgebraFirstTermValue
  map_zero' := groupAlgebraFirstTermValue_zero
  map_one' := by
    have h : GroupAlgebraHasFirstTerm (1 : MonoidAlgebra D G) 1 1 := by
      refine ⟨?_, one_ne_zero, fun g hg => ?_⟩
      · simp [MonoidAlgebra.one_def]
      · simp [MonoidAlgebra.one_def, hg.ne']
    rw [groupAlgebraFirstTermValue_eq h]
    exact congrArg (fun a : G × Dˣ => (a : WithZero (G × Dˣ)))
      (Prod.ext rfl (Units.ext rfl))
  map_mul' r s := by
    classical
    by_cases hr : r.support.Nonempty
    · by_cases hs : s.support.Nonempty
      · let a := GroupAlgebraHasFirstTerm.of_min_support r hr
        let b := GroupAlgebraHasFirstTerm.of_min_support s hs
        rw [groupAlgebraFirstTermValue_eq (a.mul b), groupAlgebraFirstTermValue_eq a,
          groupAlgebraFirstTermValue_eq b, ← WithZero.coe_mul]
        exact congrArg (fun x : G × Dˣ => (x : WithZero (G × Dˣ))) (Prod.ext rfl (Units.ext rfl))
      · have hs' : s = 0 := not_ne_iff.mp (mt Finsupp.support_nonempty_iff.mpr hs)
        subst s
        rw [mul_zero, groupAlgebraFirstTermValue_zero, mul_zero]
    · have hr' : r = 0 := not_ne_iff.mp (mt Finsupp.support_nonempty_iff.mpr hr)
      subst r
      rw [zero_mul, groupAlgebraFirstTermValue_zero, zero_mul]

theorem groupAlgebraFirstTerm_eq {r : MonoidAlgebra D G} {g : G} {a : D}
    (h : GroupAlgebraHasFirstTerm r g a) :
    groupAlgebraFirstTerm r = ((g, Units.mk0 a h.2.1) : G × Dˣ) :=
  groupAlgebraFirstTermValue_eq h

theorem groupAlgebraFirstTerm_ne_zero {r : MonoidAlgebra D G} (hr : r ≠ 0) :
    groupAlgebraFirstTerm r ≠ (0 : WithZero (G × Dˣ)) := by
  rw [groupAlgebraFirstTerm_eq (GroupAlgebraHasFirstTerm.of_min_support r
    (Finsupp.support_nonempty_iff.mpr hr))]
  exact WithZero.coe_ne_zero

end
end HZFormalization
