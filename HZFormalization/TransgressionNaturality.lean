import HZFormalization.FiveTerm

/-! # Naturality of the integral transgression -/

universe u

namespace HZFormalization

open Finsupp

variable {G H G' H' : Type u} [Group G] [Group H] [Group G'] [Group H']
  (f : G →* H) (f' : G' →* H') (a : G →* G') (b : H →* H')
  (h : f'.comp a = b.comp f)

include h in
private theorem pairMap_square (x : G × G →₀ IntegralCoefficients.{u}) :
    lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f' f') (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map a a) x) =
      lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map b b) (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) x) := by
  have heq : Prod.map f' f' ∘ Prod.map a a = Prod.map b b ∘ Prod.map f f := by
    funext p
    exact Prod.ext (DFunLike.congr_fun h p.1) (DFunLike.congr_fun h p.2)
  change mapDomain (Prod.map f' f') (mapDomain (Prod.map a a) x) =
    mapDomain (Prod.map b b) (mapDomain (Prod.map f f) x)
  rw [← mapDomain_comp, ← mapDomain_comp, heq]

/-- Naturality for any commuting square of surjections. On cycles the proof uses the
image of a lift for the first row as the lift for the second row. -/
theorem integralTransgression_natural (hf : Function.Surjective f) (hf' : Function.Surjective f')
    (z : IntegralHomology H 2) :
    integralTransgression f' hf' (integralHomologyMap b 2 z) =
      (RelativeAbelianization.map a (ker_le_comap_of_square f f' a b h)).toAdditive
        (integralTransgression f hf z) := by
  obtain ⟨y, rfl⟩ := integralBarClassTwo_surjective H z
  obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective (hf.prodMap hf) y.val
  let x' := lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map a a) x
  let y' := integralBarCycleMapTwo b y
  have hx' : lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f' f') x' = y'.val := by
    change lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f' f') x' =
      lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map b b) y.val
    rw [pairMap_square f f' a b h]
    exact congrArg (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map b b)) hx
  have hy : trivialBarBoundary IntegralCoefficients.{u} H (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) x) = 0 := by
    rw [show lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) x = y.val from hx]
    exact y.property
  have hy' : trivialBarBoundary IntegralCoefficients.{u} H' (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f' f') x') = 0 := by
    rw [hx']
    exact y'.property
  have hboundary : relativeBarOneMap f f' a b h (relativeBoundaryOfLift f x hy) =
      relativeBoundaryOfLift f' x' hy' := by
    apply Subtype.ext
    simp only [coe_relativeBarOneMap, coe_relativeBoundaryOfLift]
    exact LinearMap.congr_fun (trivialBarBoundary_natural IntegralCoefficients.{u} a) x
  rw [integralBarClassTwo_natural b]
  change relativeBarH1Equiv f' hf' (barConnecting f' hf' (integralBarClassTwo H' y')) =
    (RelativeAbelianization.map a (ker_le_comap_of_square f f' a b h)).toAdditive
      (relativeBarH1Equiv f hf (barConnecting f hf (integralBarClassTwo H y)))
  rw [barConnecting_of_lift f' hf' y' x' hx', barConnecting_of_lift f hf y x hx, ← hboundary]
  exact relativeBarH1Equiv_natural_class f f' a b h hf hf' (relativeBoundaryOfLift f x hy)

end HZFormalization
