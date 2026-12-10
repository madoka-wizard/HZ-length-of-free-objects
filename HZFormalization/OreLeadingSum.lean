import HZFormalization.GroupAlgebraFirstTerm

/-! # The first term of a sum of Ore fractions with different leading exponents -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

variable {G D : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]
  [DivisionRing D]

theorem groupAlgebraHasFirstTerm_of_eq {r : MonoidAlgebra D G} {g : G} {a : Dˣ}
    (h : groupAlgebraFirstTerm r = ((g, a) : G × Dˣ)) : GroupAlgebraHasFirstTerm r g (a : D) := by
  have hr : r ≠ 0 := by
    intro hr
    rw [hr, map_zero] at h
    exact WithZero.coe_ne_zero h.symm
  let hs := Finsupp.support_nonempty_iff.mpr hr
  let hh := GroupAlgebraHasFirstTerm.of_min_support r hs
  have eq := WithZero.coe_inj.mp ((groupAlgebraFirstTerm_eq hh).symm.trans h)
  have hg : r.support.min' hs = g := congrArg Prod.fst eq
  have ha : r (r.support.min' hs) = (a : D) := congrArg (fun p : G × Dˣ => (p.2 : D)) eq
  exact hg ▸ ha ▸ hh

variable {R : Type*} [Ring R] [Nontrivial R] [OreSet R⁰]

/-- First terms of numerators under an injective map into polynomials over a division ring. -/
def orePolynomialNumeratorTerm (p : R →+* MonoidAlgebra D G) : R →*₀ WithZero (G × Dˣ) :=
  groupAlgebraFirstTerm.comp p.toMonoidWithZeroHom

omit [OreSet R⁰] in
theorem orePolynomialNumeratorTerm_ne_zero (p : R →+* MonoidAlgebra D G) (hp : Function.Injective p)
    (s : R⁰) : orePolynomialNumeratorTerm p s ≠ 0 := by
  apply groupAlgebraFirstTerm_ne_zero
  intro h
  exact nonZeroDivisors.coe_ne_zero s (hp (h.trans (map_zero _).symm))

/-- The first term of a fraction represented by polynomials in an ordered group. -/
def orePolynomialFirstTerm (p : R →+* MonoidAlgebra D G) (hp : Function.Injective p) :
    OreFractionDivisionRing R →*₀ WithZero (G × Dˣ) :=
  oreFractionTermHom (orePolynomialNumeratorTerm p) (orePolynomialNumeratorTerm_ne_zero p hp)

@[simp] theorem orePolynomialFirstTerm_oreDiv (p : R →+* MonoidAlgebra D G) (hp : Function.Injective p)
    (r : R) (s : R⁰) :
    orePolynomialFirstTerm p hp (r /ₒ s) = (orePolynomialNumeratorTerm p s)⁻¹ * orePolynomialNumeratorTerm p r := rfl

/-- Compute the first term of a sum when the coefficients at its first possible position do not cancel. -/
theorem orePolynomialFirstTerm_add_of_le (p : R →+* MonoidAlgebra D G) (hp : Function.Injective p)
    {x y : OreFractionDivisionRing R} {g h : G} {a b : Dˣ}
    (hx : orePolynomialFirstTerm p hp x = ((g, a) : G × Dˣ))
    (hy : orePolynomialFirstTerm p hp y = ((h, b) : G × Dˣ)) (hle : g ≤ h)
    (hne : (if g = h then (a : D) + (b : D) else (a : D)) ≠ 0) :
    orePolynomialFirstTerm p hp (x + y) =
      ((g, Units.mk0 (if g = h then (a : D) + (b : D) else (a : D)) hne) : G × Dˣ) := by
  induction x using OreLocalization.ind with
  | _ r s =>
    induction y using OreLocalization.ind with
    | _ q t =>
      let u := oreDenom (s : R) t
      let v := oreNum (s : R) t
      let d : R⁰ := u * s
      have hd := orePolynomialNumeratorTerm_ne_zero p hp d
      let c := WithZero.unzero hd
      have hc : (c : WithZero (G × Dˣ)) = orePolynomialNumeratorTerm p d := WithZero.coe_unzero hd
      have huv : (u : R) * (s : R) = v * (t : R) := ore_eq (s : R) t
      have ex : r /ₒ s = ((u : R) * r) /ₒ d := OreLocalization.expand' r s u
      have ey : q /ₒ t = (v * q) /ₒ d := by
        have hd' : v * (t : R) ∈ R⁰ := huv ▸ d.property
        have e := OreLocalization.expand q t v hd'
        have eq : (⟨v * (t : R), hd'⟩ : R⁰) = d := Subtype.ext huv.symm
        simpa only [smul_eq_mul, eq] using e
      have unfoldNum (z : R) {k : G} {w : Dˣ}
          (hz : orePolynomialFirstTerm p hp (z /ₒ d) = ((k, w) : G × Dˣ)) :
          groupAlgebraFirstTerm (p z) = ((c.1 * k, c.2 * w) : G × Dˣ) := by
        rw [orePolynomialFirstTerm_oreDiv] at hz
        change orePolynomialNumeratorTerm p z = _
        rw [← Prod.mk_mul_mk, WithZero.coe_mul, hc, ← hz, mul_inv_cancel_left₀ hd]
      have ha := groupAlgebraHasFirstTerm_of_eq (unfoldNum ((u : R) * r) (ex ▸ hx))
      have hb := groupAlgebraHasFirstTerm_of_eq (unfoldNum (v * q) (ey ▸ hy))
      let coeff := if g = h then (a : D) + (b : D) else (a : D)
      have hs : GroupAlgebraHasFirstTerm (p ((u : R) * r) + p (v * q)) (c.1 * g) ((c.2 : D) * coeff) := by
        rcases lt_or_eq_of_le hle with hlt | heq
        · simpa only [coeff, if_neg hlt.ne, Units.val_mul] using ha.add_of_lt hb (mul_lt_mul_right hlt c.1)
        · subst h
          refine ⟨?_, mul_ne_zero c.2.ne_zero hne, fun j hj => ?_⟩
          · change p ((u : R) * r) (c.1 * g) + p (v * q) (c.1 * g) = _
            rw [ha.1, hb.1]
            simp only [coeff, if_true, Units.val_mul, mul_add]
          · change p ((u : R) * r) j + p (v * q) j = 0
            rw [ha.2.2 j hj, hb.2.2 j hj, add_zero]
      let a' := Units.mk0 coeff hne
      have hh : orePolynomialNumeratorTerm p ((u : R) * r + v * q) = ((c.1 * g, c.2 * a') : G × Dˣ) := by
        change groupAlgebraFirstTerm (p ((u : R) * r + v * q)) = _
        rw [map_add]
        exact (groupAlgebraFirstTerm_eq hs).trans (congrArg
          (fun w : G × Dˣ => (w : WithZero (G × Dˣ))) (Prod.ext rfl (Units.ext rfl)))
      rw [oreDiv_add_oreDiv]
      change orePolynomialFirstTerm p hp (((u : R) * r + v * q) /ₒ d) = _
      rw [orePolynomialFirstTerm_oreDiv, hh, ← Prod.mk_mul_mk, WithZero.coe_mul, hc,
        inv_mul_cancel_left₀ hd]

/-- A summand strictly earlier than the other summand determines the first term. -/
theorem orePolynomialFirstTerm_add_of_lt (p : R →+* MonoidAlgebra D G) (hp : Function.Injective p)
    {x y : OreFractionDivisionRing R} {g h : G} {a b : Dˣ}
    (hx : orePolynomialFirstTerm p hp x = ((g, a) : G × Dˣ))
    (hy : orePolynomialFirstTerm p hp y = ((h, b) : G × Dˣ)) (hlt : g < h) :
    orePolynomialFirstTerm p hp (x + y) = ((g, a) : G × Dˣ) := by
  have hn : (if g = h then (a : D) + (b : D) else (a : D)) ≠ 0 := by
    rw [if_neg hlt.ne]
    exact a.ne_zero
  refine (orePolynomialFirstTerm_add_of_le p hp hx hy hlt.le hn).trans ?_
  apply congrArg (fun z : G × Dˣ => (z : WithZero (G × Dˣ)))
  exact Prod.ext rfl (Units.ext (if_neg hlt.ne))

/-- At the same first exponent, add the two coefficients when their sum is nonzero. -/
theorem orePolynomialFirstTerm_add_same (p : R →+* MonoidAlgebra D G) (hp : Function.Injective p)
    {x y : OreFractionDivisionRing R} {g : G} {a b : Dˣ}
    (hx : orePolynomialFirstTerm p hp x = ((g, a) : G × Dˣ))
    (hy : orePolynomialFirstTerm p hp y = ((g, b) : G × Dˣ))
    (hne : (a : D) + (b : D) ≠ 0) :
    orePolynomialFirstTerm p hp (x + y) = ((g, Units.mk0 ((a : D) + (b : D)) hne) : G × Dˣ) := by
  have hn : (if g = g then (a : D) + (b : D) else (a : D)) ≠ 0 := by simpa using hne
  refine (orePolynomialFirstTerm_add_of_le p hp hx hy le_rfl hn).trans ?_
  apply congrArg (fun z : G × Dˣ => (z : WithZero (G × Dˣ)))
  exact Prod.ext rfl (Units.ext (if_pos rfl))

end
end HZFormalization
