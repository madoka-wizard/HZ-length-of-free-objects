import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.OreLocalization.Ring

/-! # Injectivity over a left Ore domain -/

namespace HZFormalization

open scoped nonZeroDivisors

/-- Lemma 6.7, in a form that works with any division ring containing the left Ore domain.
The `R`-module structure is restriction of scalars along `ι`. -/
theorem injective_restrictScalars_of_ore {R D V : Type*} [Ring R] [Nontrivial R]
    [NoZeroDivisors R] [OreLocalization.OreSet R⁰] [DivisionRing D]
    [AddCommGroup V] [Module D V] (ι : R →+* D) (hι : Function.Injective ι) :
    letI : Module R V := Module.compHom V ι
    Module.Injective R V := by
  letI : Module R V := Module.compHom V ι
  apply Module.Baer.injective
  intro I g
  by_cases hI : I = ⊥
  · refine ⟨0, ?_⟩
    intro x hx
    have hx0 : x = 0 := by simpa [hI] using hx
    subst x
    change 0 = g 0
    simp
  obtain ⟨u, hu, hune⟩ := (Submodule.ne_bot_iff I).mp hI
  have hiune : ι u ≠ 0 := fun h => hune (hι (by simpa using h))
  let c : V := (ι u)⁻¹ • g ⟨u, hu⟩
  have hcu : (ι u) • c = g ⟨u, hu⟩ := by
    dsimp only [c]
    rw [smul_smul, mul_inv_cancel₀ hiune, one_smul]
  refine ⟨(LinearMap.id : R →ₗ[R] R).smulRight c, ?_⟩
  intro v hv
  let denominator : R⁰ := ⟨u, mem_nonZeroDivisors_iff_ne_zero.mpr hune⟩
  obtain ⟨r, s, hrs⟩ := OreLocalization.oreCondition v denominator
  have hlinear : (s : R) • (⟨v, hv⟩ : I) = r • (⟨u, hu⟩ : I) := Subtype.ext hrs
  have hsne : ι (s : R) ≠ 0 := fun h =>
    mem_nonZeroDivisors_iff_ne_zero.mp s.property (hι (by simpa using h))
  have heq : ι (s : R) • g ⟨v, hv⟩ = ι (s : R) • (ι v • c) := by
    calc
      _ = ι r • g ⟨u, hu⟩ := by
        change (s : R) • g ⟨v, hv⟩ = r • g ⟨u, hu⟩
        simpa only [map_smul] using congrArg g hlinear
      _ = ι r • (ι u • c) := by rw [hcu]
      _ = ι (r * u) • c := by rw [ι.map_mul, mul_smul]
      _ = ι ((s : R) * v) • c := by rw [hrs]
      _ = _ := by rw [ι.map_mul, mul_smul]
  change ι v • c = g ⟨v, hv⟩
  have hcancel := congrArg (fun z : V => (ι (s : R))⁻¹ • z) heq.symm
  simpa only [← mul_smul ((ι (s : R))⁻¹) (ι (s : R)), inv_mul_cancel₀ hsne, one_smul]
    using hcancel

/-- The numerator map to an Ore localization is injective exactly when the denominators
act injectively. This applies to the module embeddings in Lemma 6.12 and Proposition 6.14. -/
theorem oreNumerator_injective_iff {R X : Type*} [Monoid R] {S : Submonoid R}
    [OreLocalization.OreSet S] [MulAction R X] :
    Function.Injective (fun x : X => OreLocalization.oreDiv x (1 : S)) ↔
      ∀ s : S, Function.Injective (fun x : X => (s : R) • x) := by
  constructor
  · intro hinjective s x y h
    exact hinjective (OreLocalization.oreDiv_eq_iff.mpr ⟨s, s, h.symm, by simp⟩)
  · intro hregular x y h
    obtain ⟨u, v, huv, hdenom⟩ := OreLocalization.oreDiv_eq_iff.mp h
    have hv : (u : R) = v := by simpa using hdenom
    subst v
    exact (hregular u huv).symm

end HZFormalization
