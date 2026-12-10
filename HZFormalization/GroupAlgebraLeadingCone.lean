import HZFormalization.GroupAlgebraSmallProducts

/-! # The leading coefficient cone of a biordered group algebra -/

namespace HZFormalization

open scoped Pointwise

variable {G : Type*} [LinearOrder G]

/-- The coefficient at `g` is positive and all coefficients at earlier group elements vanish. -/
def GroupAlgebraPositive (x : MonoidAlgebra ℚ G) : Prop :=
  ∃ g, 0 < x g ∧ ∀ h, h < g → x h = 0

namespace GroupAlgebraPositive

@[simp] theorem not_zero : ¬ GroupAlgebraPositive (0 : MonoidAlgebra ℚ G) := by
  rintro ⟨g, hg, _⟩
  exact (lt_irrefl (0 : ℚ)) hg

theorem single (g : G) {q : ℚ} (hq : 0 < q) : GroupAlgebraPositive (MonoidAlgebra.single g q) := by
  refine ⟨g, ?_, ?_⟩
  · simpa
  · intro h hh
    simp [hh.ne']

theorem one [Group G] : GroupAlgebraPositive (1 : MonoidAlgebra ℚ G) :=
  single 1 zero_lt_one

theorem or_neg_of_ne_zero {x : MonoidAlgebra ℚ G} (hx : x ≠ 0) :
    GroupAlgebraPositive x ∨ GroupAlgebraPositive (-x) := by
  classical
  have hs := Finsupp.support_nonempty_iff.mpr hx
  let g := x.support.min' hs
  have hg : x g ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hs)
  have hzero (h : G) (hh : h < g) : x h = 0 := by
    by_contra hne
    exact hh.not_ge (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hne))
  rcases hg.lt_or_gt with hn | hp
  · exact Or.inr ⟨g, neg_pos.mpr hn, fun h hh => by simp [hzero h hh]⟩
  · exact Or.inl ⟨g, hp, hzero⟩

theorem not_neg {x : MonoidAlgebra ℚ G} (hx : GroupAlgebraPositive x) :
    ¬ GroupAlgebraPositive (-x) := by
  rintro ⟨h, hh, hh0⟩
  obtain ⟨g, hg, hg0⟩ := hx
  rcases lt_trichotomy g h with hlt | heq | hgt
  · have hz := hh0 g hlt
    rw [MonoidAlgebra.neg_apply, neg_eq_zero] at hz
    exact hg.ne' hz
  · subst h
    exact (not_lt_of_ge (le_of_lt hg)) (neg_pos.mp hh)
  · exact (neg_pos.mp hh).ne (hg0 h hgt)

theorem add {x y : MonoidAlgebra ℚ G} (hx : GroupAlgebraPositive x)
    (hy : GroupAlgebraPositive y) : GroupAlgebraPositive (x + y) := by
  obtain ⟨g, hg, hg0⟩ := hx
  obtain ⟨h, hh, hh0⟩ := hy
  rcases lt_trichotomy g h with hlt | heq | hgt
  · refine ⟨g, ?_, fun j hj => ?_⟩
    · simpa [hh0 g hlt] using hg
    · simp [hg0 j hj, hh0 j (hj.trans hlt)]
  · subst h
    exact ⟨g, add_pos hg hh, fun j hj => by simp [hg0 j hj, hh0 j hj]⟩
  · refine ⟨h, ?_, fun j hj => ?_⟩
    · simpa [hg0 h hgt] using hh
    · simp [hg0 j (hj.trans hgt), hh0 j hj]

variable [Group G] [MulLeftStrictMono G] [MulRightStrictMono G]

theorem mul {x y : MonoidAlgebra ℚ G} (hx : GroupAlgebraPositive x)
    (hy : GroupAlgebraPositive y) : GroupAlgebraPositive (x * y) := by
  classical
  obtain ⟨g, hg, hg0⟩ := hx
  obtain ⟨h, hh, hh0⟩ := hy
  have hgle {a : G} (ha : a ∈ x.support) : g ≤ a :=
    le_of_not_gt fun hlt => (Finsupp.mem_support_iff.mp ha) (hg0 a hlt)
  have hhle {b : G} (hb : b ∈ y.support) : h ≤ b :=
    le_of_not_gt fun hlt => (Finsupp.mem_support_iff.mp hb) (hh0 b hlt)
  have mulLELeft (a : G) : Monotone (fun b : G => a * b) :=
    (show StrictMono (fun b : G => a * b) from fun _ _ hab => mul_lt_mul_right hab a).monotone
  have mulLERight (b : G) : Monotone (fun a : G => a * b) :=
    (show StrictMono (fun a : G => a * b) from fun _ _ hab => mul_lt_mul_left hab b).monotone
  have hunique : UniqueMul x.support y.support g h := by
    intro a b ha hb hab
    refine ⟨(hgle ha).antisymm' (le_of_not_gt fun hlt => ?_),
      (hhle hb).antisymm' (le_of_not_gt fun hlt => ?_)⟩
    · exact (lt_of_lt_of_le (mul_lt_mul_left hlt h)
        (mulLELeft a (hhle hb))).ne hab.symm
    · exact (lt_of_le_of_lt (mulLERight h (hgle ha))
        (mul_lt_mul_right hlt a)).ne hab.symm
  refine ⟨g * h, ?_, fun j hj => ?_⟩
  · rw [MonoidAlgebra.mul_apply_mul_eq_mul_of_uniqueMul hunique]
    exact mul_pos hg hh
  · by_contra hj0
    have hjSupp := MonoidAlgebra.support_mul x y (Finsupp.mem_support_iff.mpr hj0)
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hjSupp
    exact hj.not_ge (le_trans (mulLERight h (hgle ha)) (mulLELeft a (hhle hb)))

end GroupAlgebraPositive
end HZFormalization
