import HZFormalization.OreAntiInvolution
import HZFormalization.PositiveConeOrder

/-! # Extending an ordered domain's order to its left Ore fractions -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
  [OreSet R⁰]

private theorem exists_oreDiv_positive_denominator (x : OreFractionDivisionRing R) :
    ∃ (r : R) (s : R⁰), 0 < (s : R) ∧ x = r /ₒ s := by
  induction x using OreLocalization.ind with
  | _ r s =>
    rcases (mem_nonZeroDivisors_iff_ne_zero.mp s.property).lt_or_gt with hneg | hpos
    · let t : R⁰ := ⟨-(s : R), mem_nonZeroDivisors_iff_ne_zero.mpr (neg_ne_zero.mpr hneg.ne)⟩
      refine ⟨-r, t, neg_pos.mpr hneg, ?_⟩
      have ht : (-1 : R) * (s : R) ∈ R⁰ := by simp
      simpa only [smul_eq_mul, neg_mul, one_mul] using OreLocalization.expand r s (-1) ht
    · exact ⟨r, s, hpos, rfl⟩

private theorem pos_iff_pos_of_oreDiv_eq {r q : R} {s t : R⁰}
    (hs : 0 < (s : R)) (ht : 0 < (t : R)) (h : r /ₒ s = q /ₒ t) : 0 < r ↔ 0 < q := by
  obtain ⟨u, v, hr, hd⟩ := oreDiv_eq_iff.mp h
  change (u : R) * q = v * r at hr
  change (u : R) * (t : R) = v * (s : R) at hd
  have hstep {a b : R} (ha : 0 < a) (hr' : a * q = b * r)
      (hd' : a * (t : R) = b * (s : R)) : 0 < r ↔ 0 < q := by
    have hb : 0 < b := (mul_pos_iff_of_pos_right hs).mp (hd' ▸ mul_pos ha ht)
    rw [← mul_pos_iff_of_pos_left hb (b := r), ← mul_pos_iff_of_pos_left ha (b := q), hr']
  rcases (mem_nonZeroDivisors_iff_ne_zero.mp u.property).lt_or_gt with hneg | hpos
  · exact hstep (b := -v) (neg_pos.mpr hneg) (by simp only [neg_mul, hr]) (by simp only [neg_mul, hd])
  · exact hstep hpos hr hd

/-- A left fraction is positive if it has a positive numerator and positive denominator. -/
def OreFractionPositive (x : OreFractionDivisionRing R) : Prop :=
  ∃ (r : R) (s : R⁰), 0 < r ∧ 0 < (s : R) ∧ x = r /ₒ s

namespace OreFractionPositive

theorem oreDiv_iff (r : R) (s : R⁰) (hs : 0 < (s : R)) :
    OreFractionPositive (r /ₒ s) ↔ 0 < r := by
  constructor
  · rintro ⟨q, t, hq, ht, h⟩
    exact (pos_iff_pos_of_oreDiv_eq hs ht h).mpr hq
  · exact fun hr => ⟨r, s, hr, hs, rfl⟩

theorem not_zero : ¬ OreFractionPositive (0 : OreFractionDivisionRing R) := by
  rw [← zero_oreDiv (1 : R⁰), oreDiv_iff _ _ (show 0 < ((1 : R⁰) : R) from zero_lt_one)]
  exact lt_irrefl 0

theorem one : OreFractionPositive (1 : OreFractionDivisionRing R) :=
  ⟨1, 1, zero_lt_one, zero_lt_one, OreLocalization.one_def⟩

theorem not_neg {x : OreFractionDivisionRing R} (hx : OreFractionPositive x) :
    ¬ OreFractionPositive (-x) := by
  obtain ⟨r, s, hr, hs, rfl⟩ := hx
  rw [OreLocalization.neg_def, oreDiv_iff _ _ hs, neg_pos]
  exact not_lt_of_gt hr

theorem or_neg_of_ne_zero {x : OreFractionDivisionRing R} (hx : x ≠ 0) :
    OreFractionPositive x ∨ OreFractionPositive (-x) := by
  obtain ⟨r, s, hs, rfl⟩ := exists_oreDiv_positive_denominator x
  have hr : r ≠ 0 := by rintro rfl; exact hx (zero_oreDiv s)
  rw [OreLocalization.neg_def, oreDiv_iff _ _ hs, oreDiv_iff _ _ hs, neg_pos]
  exact hr.lt_or_gt.symm

private theorem exists_positive_ore_witness {r : R} {s : R⁰} (hr : 0 < r)
    (hs : 0 < (s : R)) : ∃ (u : R⁰) (v : R),
      0 < (u : R) ∧ 0 < v ∧ (u : R) * r = v * (s : R) := by
  let u := oreDenom r s
  let v := oreNum r s
  have h : (u : R) * r = v * (s : R) := ore_eq r s
  rcases (mem_nonZeroDivisors_iff_ne_zero.mp u.property).lt_or_gt with hneg | hpos
  · let t : R⁰ := ⟨-(u : R), mem_nonZeroDivisors_iff_ne_zero.mpr (neg_ne_zero.mpr hneg.ne)⟩
    have ht : 0 < (t : R) := neg_pos.mpr hneg
    have h' : (t : R) * r = -v * (s : R) := by change (-(u : R)) * r = _; simp only [neg_mul, h]
    exact ⟨t, -v, ht, (mul_pos_iff_of_pos_right hs).mp (h' ▸ mul_pos ht hr), h'⟩
  · exact ⟨u, v, hpos, (mul_pos_iff_of_pos_right hs).mp (h ▸ mul_pos hpos hr), h⟩

theorem add {x y : OreFractionDivisionRing R} (hx : OreFractionPositive x)
    (hy : OreFractionPositive y) : OreFractionPositive (x + y) := by
  obtain ⟨r, s, hr, hs, rfl⟩ := hx
  obtain ⟨q, t, hq, ht, rfl⟩ := hy
  obtain ⟨u, v, hu, hv, h⟩ := exists_positive_ore_witness hs ht
  rw [oreDiv_add_char s t v u h]
  exact ⟨_, _, add_pos (mul_pos hu hr) (mul_pos hv hq), mul_pos hu hs, rfl⟩

theorem mul {x y : OreFractionDivisionRing R} (hx : OreFractionPositive x)
    (hy : OreFractionPositive y) : OreFractionPositive (x * y) := by
  obtain ⟨r, s, hr, hs, rfl⟩ := hx
  obtain ⟨q, t, hq, ht, rfl⟩ := hy
  obtain ⟨u, v, hu, hv, h⟩ := exists_positive_ore_witness hr ht
  rw [oreDiv_mul_char r q s t v u h]
  exact ⟨_, _, mul_pos hv hq, mul_pos hu hs, rfl⟩

end OreFractionPositive

/-- The linear order whose positive elements are exactly the fractions
with positive numerator and positive denominator. -/
@[implicit_reducible]
def oreFractionOrder : LinearOrder (OreFractionDivisionRing R) :=
  positiveConeOrder OreFractionPositive OreFractionPositive.not_zero (fun _ _ => OreFractionPositive.add)
    (fun _ => OreFractionPositive.not_neg) (fun _ => OreFractionPositive.or_neg_of_ne_zero)

local instance : LinearOrder (OreFractionDivisionRing R) := oreFractionOrder

theorem oreFractionOrder_isStrictOrderedRing : IsStrictOrderedRing (OreFractionDivisionRing R) :=
  positiveConeOrder_isStrictOrderedRing OreFractionPositive OreFractionPositive.not_zero
    (fun _ _ => OreFractionPositive.add) (fun _ => OreFractionPositive.not_neg) (fun _ => OreFractionPositive.or_neg_of_ne_zero)
    OreFractionPositive.one (fun _ _ => OreFractionPositive.mul)

theorem oreFraction_oreDiv_pos_iff (r : R) (s : R⁰) (hs : 0 < (s : R)) :
    (0 : OreFractionDivisionRing R) < r /ₒ s ↔ 0 < r := by
  change OreFractionPositive ((r /ₒ s : OreFractionDivisionRing R) - 0) ↔ 0 < r
  rw [sub_zero]
  exact OreFractionPositive.oreDiv_iff r s hs

theorem oreFraction_numerator_pos_iff (r : R) :
    0 < oreFractionNumerator R r ↔ 0 < r := by
  exact oreFraction_oreDiv_pos_iff r 1 zero_lt_one

end
end HZFormalization
