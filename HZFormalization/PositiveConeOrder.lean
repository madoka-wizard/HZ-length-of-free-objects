import Mathlib.Algebra.Order.Ring.Defs

/-! # Ordered rings constructed from a positive cone -/

namespace HZFormalization

section

variable {A : Type*} [AddCommGroup A] (P : A → Prop)
  (hZero : ¬ P 0) (hAdd : ∀ ⦃a b⦄, P a → P b → P (a + b))
  (hNeg : ∀ ⦃a⦄, P a → ¬ P (-a)) (hTotal : ∀ ⦃a⦄, a ≠ 0 → P a ∨ P (-a))

/-- The linear order defined by a positive cone in an abelian group. -/
@[implicit_reducible]
noncomputable def positiveConeOrder : LinearOrder A := by
  classical
  refine
    { le := fun a b => a = b ∨ P (b - a)
      lt := fun a b => P (b - a)
      le_refl := fun _ => Or.inl rfl
      le_trans := ?_
      le_antisymm := ?_
      lt_iff_le_not_ge := ?_
      le_total := ?_
      toDecidableLE := fun _ _ => Classical.propDecidable _ }
  · intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr (by simpa only [sub_add_sub_cancel] using hAdd hbc hab)
  · intro a b
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · exact hZero (by simpa only [sub_self] using h)
      · exact hNeg h (by simpa only [neg_sub] using hba)
    · rintro ⟨rfl | h, hn⟩
      · exact False.elim (hn (Or.inl rfl))
      · exact h
  · intro a b hab hba
    rcases hab with hab | hab
    · exact hab
    rcases hba with hba | hba
    · exact hba.symm
    exact False.elim (hNeg hab (by simpa only [neg_sub] using hba))
  · intro a b
    by_cases hab : a = b
    · exact Or.inl (Or.inl hab)
    rcases hTotal (sub_ne_zero.mpr (Ne.symm hab)) with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (by simpa only [neg_sub] using h))

theorem positiveConeOrder_lt_iff {a b : A} :
    letI := positiveConeOrder P hZero hAdd hNeg hTotal
    a < b ↔ P (b - a) := Iff.rfl

theorem positiveConeOrder_isOrderedAddMonoid :
    letI := positiveConeOrder P hZero hAdd hNeg hTotal
    IsOrderedAddMonoid A := by
  letI := positiveConeOrder P hZero hAdd hNeg hTotal
  have hm (a b : A) (h : a ≤ b) (c : A) : a + c ≤ b + c := by
    change a = b ∨ P (b - a) at h
    change a + c = b + c ∨ P ((b + c) - (a + c))
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (by simpa only [add_sub_add_right_eq_sub] using h)
  exact ⟨hm, fun a b h c => by simpa only [add_comm c] using hm a b h c⟩

end

section Ring

variable {R : Type*} [Ring R] [Nontrivial R] (P : R → Prop)
  (hZero : ¬ P 0) (hAdd : ∀ ⦃a b⦄, P a → P b → P (a + b))
  (hNeg : ∀ ⦃a⦄, P a → ¬ P (-a)) (hTotal : ∀ ⦃a⦄, a ≠ 0 → P a ∨ P (-a))

theorem positiveConeOrder_isStrictOrderedRing (hOne : P 1)
    (hMul : ∀ ⦃a b⦄, P a → P b → P (a * b)) :
    letI := positiveConeOrder P hZero hAdd hNeg hTotal
    IsStrictOrderedRing R := by
  letI := positiveConeOrder P hZero hAdd hNeg hTotal
  letI := positiveConeOrder_isOrderedAddMonoid P hZero hAdd hNeg hTotal
  have h : ∀ x : R, 0 < x ↔ P x := fun x => by
    change P (x - 0) ↔ P x
    rw [sub_zero]
  letI : ZeroLEOneClass R := ⟨((h 1).mpr hOne).le⟩
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb =>
    (h _).mpr (hMul ((h a).mp ha) ((h b).mp hb))

end Ring
end HZFormalization
