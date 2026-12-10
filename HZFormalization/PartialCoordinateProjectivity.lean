import HZFormalization.PartialCoordinateFiniteSystems
import HZFormalization.PartialCoordinateDiagonalModule
import HZFormalization.FiniteEquationProjectivity

/-! # Projectivity of the proper-coordinate fraction algebra -/

namespace HZFormalization

open scoped BigOperators nonZeroDivisors
open OreLocalization

noncomputable section

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000

attribute [local instance] groupPowerOreSet partialCoordinateOreSet diagonalNumeratorModule partialCoordinateDiagonalModule

variable (G I : Type u) [Group G] [IsSolvable G] [UniqueProds G]
  [DecidableEq I] [Nontrivial I] [OreSet (MonoidAlgebra ℚ G)⁰]

local notation "S" => MonoidAlgebra ℚ G
local notation "U" => MonoidAlgebra ℚ (I → G)
local notation "D" => GroupPowerFraction G I
local notation "K" => groupPowerPartialSubalgebra G I
local notation "N" => oreFractionNumerator U

/-- A finite summand of the numerator algebra stays closed under finite equation solving
after moving it by a right denominator. -/
theorem partialCoordinateShift_finiteEquationClosed (s : partialCoordinateDenominators G I)
    (P : Submodule S U) (r : U →ₗ[S] P) (hr : r.comp P.subtype = LinearMap.id) :
    FiniteEquationClosed ((partialCoordinateShift G I s).comp P.subtype).range := by
  classical
  let j := (partialCoordinateShift G I s).comp P.subtype
  let E := LinearEquiv.ofInjective j ((partialCoordinateShift_injective G I s).comp Subtype.val_injective)
  intro A B _ c a x h
  let a₀ (i : A) := E.symm (a i)
  have ha (i : A) : (partialCoordinateShift G I s (a₀ i : U) : D) = ((a i : K) : D) :=
    congrArg (fun z : j.range => ((z : K) : D)) (E.apply_symm_apply (a i))
  let x' (j : B) := (x j : D) * N s.val
  have hx' (j : B) : x' j ∈ K :=
    (K).mul_mem (x j).property (groupPowerPartialSubalgebra_numerator_mem G s.val)
  have hsum (i : A) : ∑ j, N (groupPowerDiagonalGroupAlgebraMap G I (c i j)) * (x j : D) =
      ((a i : K) : D) := by
    have hh := congrArg (fun z : K => (z : D)) (h i)
    change (K).val (∑ j, c i j • x j) = ((a i : K) : D) at hh
    simpa only [map_sum, partialCoordinate_smul_val] using hh
  have heq (i : A) : ∑ j, N (groupPowerDiagonalGroupAlgebraMap G I (c i j)) * x' j =
      N (a₀ i : U) := by
    calc
      _ = (∑ j, N (groupPowerDiagonalGroupAlgebraMap G I (c i j)) * (x j : D)) * N s.val := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ = ((a i : K) : D) * N s.val := congrArg (· * N s.val) (hsum i)
      _ = _ := by rw [← ha i, partialCoordinateShift_mul_denominator]
  obtain ⟨z, hz⟩ := partialCoordinate_solve_finite G c (fun i => (a₀ i : U)) x' hx' heq
  refine ⟨fun j => E (r (z j)), ?_⟩
  intro i
  apply E.symm.injective
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply]
  change ∑ j, c i j • r (z j) = a₀ i
  have hz' : ∑ j, c i j • z j = (a₀ i : U) := hz i
  have hh := (congrArg r hz').trans (DFunLike.congr_fun hr (a₀ i))
  simpa only [map_sum, map_smul] using hh

/-- The concrete coefficient algebra of Lemma 6.8 is projective over the diagonal group algebra. -/
theorem partialCoordinate_projective [Finite I] [Countable G] : Module.Projective S K := by
  classical
  letI : DecidableEq D := Classical.decEq _
  letI : DecidableEq U := Classical.decEq _
  letI := countable_partialCoordinateLocalization G I
  letI : Countable K := (partialCoordinateLocalizationEquiv G I).surjective.countable
  letI := diagonalNumerator_free G I (Classical.choice (inferInstance : Nonempty I))
  apply projective_of_countable_finiteEquationClosed
  intro T
  obtain ⟨s, hs⟩ := partialCoefficients_exists_common_right_denominator G
    (T.image (Subtype.val : K → D)) (by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact x.property)
  have hex (x : T) : ∃ z : U, ((x.val : K) : D) * N s.val = N z :=
    hs _ (Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩)
  let z (x : T) := Classical.choose (hex x)
  have hz (x : T) : ((x.val : K) : D) * N s.val = N (z x) := Classical.choose_spec (hex x)
  obtain ⟨P, hP, hfree, hfinite, r, hr⟩ := exists_finite_free_retract_containing (R := S) (Finset.univ.image z)
  let j := (partialCoordinateShift G I s).comp P.subtype
  let E := LinearEquiv.ofInjective j ((partialCoordinateShift_injective G I s).comp Subtype.val_injective)
  letI : Module.Free S P := hfree
  letI : Module.Finite S P := hfinite
  refine ⟨j.range, ?_, Module.Free.of_equiv E, Module.Finite.equiv E,
    partialCoordinateShift_finiteEquationClosed G I s P r hr⟩
  intro x hx
  let y : T := ⟨x, hx⟩
  have hy : z y ∈ P := hP _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
  refine ⟨⟨z y, hy⟩, ?_⟩
  exact partialCoordinateShift_of_clear G I s (z y) x (hz y)

theorem partialCoordinate_countably_generated [Finite I] [Countable G] :
    ∃ T : Set K, T.Countable ∧ Submodule.span S T = ⊤ := by
  letI := countable_partialCoordinateLocalization G I
  letI : Countable K := (partialCoordinateLocalizationEquiv G I).surjective.countable
  exact ⟨Set.univ, Set.countable_univ, Submodule.span_univ⟩

end
end HZFormalization
