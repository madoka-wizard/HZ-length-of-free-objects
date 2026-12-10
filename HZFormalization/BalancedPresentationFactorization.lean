import HZFormalization.BalancedPresentation
import Mathlib.GroupTheory.Abelianization.Defs

/-! # A balanced-presentation factorization for abelianization-surjective maps -/

universe u

namespace HZFormalization.BalancedPresentation

open scoped commutatorElement

variable {G H : Type u} [Group G] [Group H]

private theorem mapCoefficients_append (f : G →* H) (w z : EquationWord G H) :
    (w ++ z : EquationWord G H).mapCoefficients f = w.mapCoefficients f ++ z.mapCoefficients f := by
  simp [EquationWord.mapCoefficients]

private theorem mapCoefficients_inverse (f : G →* H) (w : EquationWord G H) :
    w.inverse.mapCoefficients f = (w.mapCoefficients f).inverse := by
  simp only [EquationWord.mapCoefficients, EquationWord.inverse, ← List.map_reverse, List.map_map]
  apply congrArg (fun k : EquationLetter G H → EquationLetter H H => w.reverse.map k)
  funext l
  cases l <;> simp [EquationLetter.inverse, EquationLetter.mapCoefficients]

/-- Values of balanced words evaluated at the assignment that names each target element. -/
private noncomputable def balancedValues (f : G →* H) : Subgroup H where
  carrier := {h | ∃ w : EquationWord G H, (∀ j, w.exponent j = 0) ∧ (w.mapCoefficients f).eval id = h}
  one_mem' := ⟨[], fun _ => rfl, rfl⟩
  mul_mem' := by
    rintro x y ⟨w, hw, hval⟩ ⟨z, hz, hval'⟩
    refine ⟨w ++ z, fun j => by simp [hw j, hz j], ?_⟩
    rw [mapCoefficients_append, EquationWord.eval_append, hval, hval']
  inv_mem' := by
    rintro x ⟨w, hw, hval⟩
    refine ⟨w.inverse, fun j => by simp [hw j], ?_⟩
    rw [mapCoefficients_inverse, EquationWord.eval_inverse, hval]

private theorem commutator_le_balancedValues (f : G →* H) : commutator H ≤ balancedValues f := by
  rw [commutator_def]
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  let w : EquationWord G H := [.positive a, .positive b, .negative a, .negative b]
  refine ⟨w, ?_, ?_⟩
  · intro j
    by_cases ha : a = j <;> by_cases hb : b = j <;>
      simp [w, EquationWord.exponent, EquationLetter.exponent, ha, hb]
  · simp [w, EquationWord.mapCoefficients, EquationLetter.mapCoefficients, EquationWord.eval,
      EquationLetter.eval, commutatorElement_def, mul_assoc]

/-- An abelianization-surjective homomorphism factors through a relative balanced presentation
whose variables name the elements of its target. The second map is surjective. -/
theorem exists_surjective_factorization (f : G →* H)
    (hf : Function.Surjective (Abelianization.map f)) :
    ∃ S : BalancedSystem G H, ∃ p : Adjoined S →* H,
      Function.Surjective p ∧ p.comp (unit S) = f := by
  have choose_base (h : H) : ∃ g : G, Abelianization.of (f g) = Abelianization.of h := by
    obtain ⟨a, ha⟩ := hf (Abelianization.of h)
    obtain ⟨g, rfl⟩ := (show Function.Surjective (Abelianization.of : G →* Abelianization G) from
      QuotientGroup.mk'_surjective (commutator G)) a
    exact ⟨g, by simpa only [Abelianization.map_of] using ha⟩
  choose g hg using choose_base
  have correction (h : H) : h * (f (g h))⁻¹ ∈ commutator H := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, hg, mul_inv_cancel]
  have choose_word (h : H) : ∃ w : EquationWord G H, (∀ j, w.exponent j = 0) ∧
      (w.mapCoefficients f).eval id = h * (f (g h))⁻¹ :=
    commutator_le_balancedValues f (correction h)
  choose w hbal hval using choose_word
  let S : BalancedSystem G H :=
    { rhs := fun h => w h ++ [.coefficient (g h)]
      balanced := by
        intro h j
        rw [EquationWord.exponent_append, hbal h j]
        simp [EquationWord.exponent, EquationLetter.exponent] }
  have hsol : (S.mapCoefficients f).IsSolution id := by
    intro h
    change h = ((w h ++ [.coefficient (g h)] : EquationWord G H).mapCoefficients f).eval id
    rw [mapCoefficients_append, EquationWord.eval_append, hval h]
    simp [EquationWord.mapCoefficients, EquationLetter.mapCoefficients, EquationWord.eval, EquationLetter.eval]
  refine ⟨S, lift S f id hsol, ?_, ?_⟩
  · intro h
    exact ⟨variableValue S h, lift_variableValue S f id hsol h⟩
  · apply MonoidHom.ext
    intro a
    exact lift_unit S f id hsol a

end HZFormalization.BalancedPresentation
