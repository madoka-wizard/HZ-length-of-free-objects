import HZFormalization.Algebra.FiberDifferences
import HZFormalization.IntegralHomology

/-!
# The kernel of the bar-chain comparison in low degrees

For a surjection of groups with trivial coefficients, the kernel chain
complex gives the transgression in the five-term sequence. This file
identifies its first two chain groups and their boundary.
-/

universe u

namespace HZFormalization

open Finsupp

variable (R : Type u) [CommRing R] {G H : Type u} [Group G] [Group H]

/-- The degree-two boundary of the trivial-coefficient bar complex. -/
noncomputable def trivialBarBoundary (G : Type u) [Group G] :
    (G × G →₀ R) →ₗ[R] (G →₀ R) :=
  (groupHomology.d₂₁ (trivialCoefficients R G)).hom

@[simp] theorem trivialBarBoundary_single (p : G × G) (a : R) :
    trivialBarBoundary R G (single p a) = single p.2 a - single (p.1 * p.2) a + single p.1 a :=
  groupHomology.d₂₁_single (A := trivialCoefficients R G) p a

theorem trivialBarBoundary_natural (f : G →* H) :
    (lmapDomain R R f).comp (trivialBarBoundary R G) =
      (trivialBarBoundary R H).comp (lmapDomain R R (Prod.map f f)) := by
  apply Finsupp.lhom_ext
  rintro ⟨g, h⟩ a
  simp only [LinearMap.comp_apply]
  rw [trivialBarBoundary_single, map_add, map_sub]
  simp [map_mul]

/-- The degree-one kernel of the chain map induced by `f`. -/
noncomputable abbrev RelativeBarOne (f : G →* H) : Submodule R (G →₀ R) :=
  LinearMap.ker (lmapDomain R R f)

/-- The degree-two kernel of the chain map induced by `f`. -/
noncomputable abbrev RelativeBarTwo (f : G →* H) : Submodule R (G × G →₀ R) :=
  LinearMap.ker (lmapDomain R R (Prod.map f f))

/-- Restriction of the bar boundary to the kernel chain groups. -/
noncomputable def relativeBarBoundary (f : G →* H) : RelativeBarTwo R f →ₗ[R] RelativeBarOne R f :=
  (trivialBarBoundary R G).restrict fun x hx => by
    change lmapDomain R R f (trivialBarBoundary R G x) = 0
    have h := LinearMap.congr_fun (trivialBarBoundary_natural R f) x
    change lmapDomain R R f (trivialBarBoundary R G x) =
      trivialBarBoundary R H (lmapDomain R R (Prod.map f f) x) at h
    rw [h, LinearMap.mem_ker.mp hx, map_zero]

@[simp] theorem coe_relativeBarBoundary (f : G →* H) (x : RelativeBarTwo R f) :
    (relativeBarBoundary R f x : G →₀ R) = trivialBarBoundary R G x.val := rfl

/-- The first homology of the kernel complex, whose degree-zero term vanishes. -/
noncomputable abbrev RelativeBarH1 (f : G →* H) :=
  RelativeBarOne R f ⧸ LinearMap.range (relativeBarBoundary R f)

theorem relativeBarOne_eq_span (f : G →* H) (hf : Function.Surjective f) :
    RelativeBarOne R f = Submodule.span R
      {z | ∃ a b, f a = f b ∧ z = single a (1 : R) - single b 1} :=
  ker_lmapDomain_eq_span_fiberDifferences f hf

theorem relativeBarTwo_eq_span (f : G →* H) (hf : Function.Surjective f) :
    RelativeBarTwo R f = Submodule.span R
      {z | ∃ a b, Prod.map f f a = Prod.map f f b ∧ z = single a (1 : R) - single b 1} := by
  apply ker_lmapDomain_eq_span_fiberDifferences
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  exact ⟨(a, b), rfl⟩

end HZFormalization
