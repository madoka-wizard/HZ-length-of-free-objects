import HZFormalization.BarTransgression
import HZFormalization.CentralCocycle
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Vanishing of the second integral homology of a free group

The universal two-chain class modulo three-boundaries is a cocycle. A central
extension of a free group splits on its generators. Applied to this cocycle,
the splitting factors the universal class map through the two-boundary map.
-/

universe u

namespace HZFormalization

open Finsupp

private noncomputable abbrev BarTwoModuloBoundaries (G : Type u) [Group G] :=
  (G × G →₀ IntegralCoefficients.{u}) ⧸
    LinearMap.range (trivialBarBoundaryThree IntegralCoefficients.{u} G)

private noncomputable def barPair {G : Type u} [Group G] (g h : G) : BarTwoModuloBoundaries G :=
  (LinearMap.range (trivialBarBoundaryThree IntegralCoefficients.{u} G)).mkQ (single (g, h) 1)

private theorem barPair_cocycle {G : Type u} [Group G] (g h k : G) :
    barPair g h + barPair (g * h) k = barPair h k + barPair g (h * k) := by
  let p := LinearMap.range (trivialBarBoundaryThree IntegralCoefficients.{u} G)
  have hz : p.mkQ (trivialBarBoundaryThree IntegralCoefficients.{u} G (single (g, h, k) 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero p).mpr ⟨_, rfl⟩
  rw [trivialBarBoundaryThree_single, map_sub, map_add, map_sub] at hz
  change barPair h k - barPair (g * h) k + barPair g (h * k) - barPair g h = 0 at hz
  symm
  apply sub_eq_zero.mp
  calc
    _ = barPair h k - barPair (g * h) k + barPair g (h * k) - barPair g h := by abel
    _ = 0 := hz

private noncomputable def universalBarCocycle (G : Type u) [Group G] :
    CentralCocycle G (BarTwoModuloBoundaries G) where
  value g h := barPair g h - barPair (1 : G) 1
  one_left g := by
    have h := barPair_cocycle (1 : G) 1 g
    simp only [one_mul] at h
    rw [(add_right_cancel h).symm, sub_self]
  one_right g := by
    have h := barPair_cocycle g 1 1
    simp only [mul_one] at h
    rw [add_right_cancel h, sub_self]
  cocycle g h k := by
    rw [sub_add_sub_comm, sub_add_sub_comm, barPair_cocycle]

private theorem exists_barPair_primitive (X : Type u) :
    ∃ b : FreeGroup X → BarTwoModuloBoundaries (FreeGroup X),
      ∀ g h, barPair g h = b h - b (g * h) + b g := by
  let G := FreeGroup X
  let c := universalBarCocycle G
  let s : G →* CocycleExtension c := FreeGroup.lift fun x => ⟨0, FreeGroup.of x⟩
  have hs : (CocycleExtension.projection (c := c)).comp s = MonoidHom.id G := by
    apply FreeGroup.ext_hom
    intro x
    change (s (FreeGroup.of x)).base = FreeGroup.of x
    exact congrArg CocycleExtension.base
      (FreeGroup.lift_apply_of (f := fun y : X => (⟨0, FreeGroup.of y⟩ : CocycleExtension c)) (x := x))
  have hsbase (g : G) : (s g).base = g := DFunLike.congr_fun hs g
  refine ⟨fun g => barPair (1 : G) 1 - (s g).central, ?_⟩
  intro g h
  have hmul := congrArg CocycleExtension.central (map_mul s g h)
  rw [CocycleExtension.mul_central, hsbase, hsbase] at hmul
  change (s (g * h)).central = (s g).central + (s h).central +
    (barPair g h - barPair (1 : G) 1) at hmul
  dsimp only
  rw [hmul]
  abel

/-- The second integral homology of an arbitrary-rank free group is trivial. -/
theorem integralHomology_two_freeGroup_subsingleton (X : Type u) :
    Subsingleton (IntegralHomology (FreeGroup X) 2) := by
  let G := FreeGroup X
  obtain ⟨b, hb⟩ := exists_barPair_primitive X
  let p := LinearMap.range (trivialBarBoundaryThree IntegralCoefficients.{u} G)
  let l := Finsupp.linearCombination IntegralCoefficients.{u} b
  have hfactor : p.mkQ = l.comp (trivialBarBoundary IntegralCoefficients.{u} G) := by
    apply Finsupp.lhom_ext
    rintro ⟨g, h⟩ a
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    congr 1
    change barPair g h = l (trivialBarBoundary IntegralCoefficients.{u} G (single (g, h) 1))
    rw [trivialBarBoundary_single, map_add, map_sub]
    simp only [l, Finsupp.linearCombination_single, one_smul]
    exact hb g h
  have hzero (x : IntegralHomology G 2) : x = 0 := by
    obtain ⟨z, rfl⟩ := integralBarClassTwo_surjective G x
    apply (integralBarClassTwo_eq_zero_iff z).mpr
    apply (Submodule.Quotient.mk_eq_zero p).mp
    rw [← Submodule.mkQ_apply, hfactor]
    change l (trivialBarBoundary IntegralCoefficients.{u} G z.val) = 0
    have hz : trivialBarBoundary IntegralCoefficients.{u} G z.val = 0 := z.property
    rw [hz, map_zero]
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end HZFormalization
