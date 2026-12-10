import HZFormalization.DistinguishedCoordinateTerm
import HZFormalization.OreLeadingSum
import HZFormalization.GroupAlgebraTermNaturality

/-! # Comparison of distinguished-coordinate first terms under insertion embeddings -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

/-- Multiplicative maps from an Ore division ring agree if they agree on all numerators. -/
theorem oreFractionTermMap_ext {R T : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    [OreSet R⁰] [GroupWithZero T] {f g : OreFractionDivisionRing R →*₀ T}
    (h : ∀ r, f (oreFractionNumerator R r) = g (oreFractionNumerator R r)) : f = g := by
  apply MonoidWithZeroHom.ext
  intro x
  induction x using OreLocalization.ind with
  | _ r s =>
    have hs : oreFractionNumerator R (s : R) ≠ 0 := by
      intro hs
      exact nonZeroDivisors.coe_ne_zero s (oreFractionNumerator_injective (hs.trans (map_zero _).symm))
    have hc : oreFractionNumerator R (s : R) * (r /ₒ s) = oreFractionNumerator R r :=
      OreLocalization.mul_cancel
    apply mul_left_cancel₀ ((map_ne_zero f).mpr hs)
    calc
      f (oreFractionNumerator R (s : R)) * f (r /ₒ s) = f (oreFractionNumerator R r) := by rw [← map_mul, hc]
      _ = g (oreFractionNumerator R r) := h r
      _ = f (oreFractionNumerator R (s : R)) * g (r /ₒ s) := by rw [h, ← map_mul, hc]

variable {I J : Type*}

/-- Extend an injection of positive coordinates by fixing the distinguished coordinate. -/
def distinguishedCoordinateEmbedding (f : I ↪ J) : Option I ↪ Option J :=
  ⟨Option.map f, by
    rintro (_ | i) (_ | j) h
    · rfl
    · cases h
    · cases h
    · exact congrArg some (f.injective (Option.some.inj h))⟩

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G]

attribute [local instance] groupPowerOreSet

omit [IsSolvable G] [UniqueProds G] in
private theorem coordinateExtend_distinguished_none (f : I ↪ J) (x : Option I → G) :
    coordinateExtend (distinguishedCoordinateEmbedding f) x none = x none :=
  coordinateExtend_apply _ _ none

omit [IsSolvable G] [UniqueProds G] in
private theorem coordinateExtend_distinguished_some (f : I ↪ J) (x : Option I → G) :
    (fun j => coordinateExtend (distinguishedCoordinateEmbedding f) x (some j)) =
      coordinateExtend f (fun i => x (some i)) := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    exact (coordinateExtend_apply (distinguishedCoordinateEmbedding f) x (some i)).trans
      (coordinateExtend_apply f (fun i => x (some i)) i).symm
  · have hn : some j ∉ Set.range (distinguishedCoordinateEmbedding f) := by
      rintro ⟨(_ | i), hi⟩
      · cases hi
      · exact hj ⟨i, Option.some.inj hi⟩
    rw [coordinateExtend_apply_of_not_mem _ _ hn, coordinateExtend_apply_of_not_mem _ _ hj]

theorem distinguishedCoordinateNumerator_map (f : I ↪ J) (r : MonoidAlgebra ℚ (Option I → G)) :
    distinguishedCoordinateNumerator G J
      (MonoidAlgebra.mapDomainRingHom ℚ (coordinateExtend (distinguishedCoordinateEmbedding f)) r) =
    MonoidAlgebra.mapRingHom G (groupPowerFractionMap G f) (distinguishedCoordinateNumerator G I r) := by
  let e := distinguishedCoordinateEmbedding f
  have single (x : Option I → G) (q : ℚ) :
      distinguishedCoordinateNumerator G J
        (MonoidAlgebra.mapDomainRingHom ℚ (coordinateExtend e) (MonoidAlgebra.single x q)) =
      MonoidAlgebra.mapRingHom G (groupPowerFractionMap G f)
        (distinguishedCoordinateNumerator G I (MonoidAlgebra.single x q)) := by
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      distinguishedCoordinateNumerator_single, MonoidAlgebra.mapRingHom_single]
    rw [coordinateExtend_distinguished_none, coordinateExtend_distinguished_some]
    congr 1
    change _ = groupAlgebraOreMap (coordinateExtend f) (coordinateExtend_injective f)
      (oreFractionNumerator _ (MonoidAlgebra.single (fun i => x (some i)) q))
    simp only [groupAlgebraOreMap_numerator, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single]
  have eq : (distinguishedCoordinateNumerator G J).comp
      (MonoidAlgebra.mapDomainRingHom ℚ (coordinateExtend e)) =
      (MonoidAlgebra.mapRingHom G (groupPowerFractionMap G f)).comp
        (distinguishedCoordinateNumerator G I) :=
    MonoidAlgebra.ringHom_ext (single 1) (fun g => single g 1)
  exact DFunLike.congr_fun eq r

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

theorem distinguishedCoordinateTerm_add_of_lt {x y : GroupPowerFraction G (Option I)}
    {g h : G} {a b : (GroupPowerFraction G I)ˣ}
    (hx : distinguishedCoordinateTerm G I x = ((g, a) : G × (GroupPowerFraction G I)ˣ))
    (hy : distinguishedCoordinateTerm G I y = ((h, b) : G × (GroupPowerFraction G I)ˣ)) (hlt : g < h) :
    distinguishedCoordinateTerm G I (x + y) = ((g, a) : G × (GroupPowerFraction G I)ˣ) :=
  orePolynomialFirstTerm_add_of_lt (distinguishedCoordinateNumerator G I)
    (distinguishedCoordinateNumerator_injective G I) hx hy hlt

theorem distinguishedCoordinateTerm_add_same {x y : GroupPowerFraction G (Option I)}
    {g : G} {a b : (GroupPowerFraction G I)ˣ}
    (hx : distinguishedCoordinateTerm G I x = ((g, a) : G × (GroupPowerFraction G I)ˣ))
    (hy : distinguishedCoordinateTerm G I y = ((g, b) : G × (GroupPowerFraction G I)ˣ))
    (hne : (a : GroupPowerFraction G I) + (b : GroupPowerFraction G I) ≠ 0) :
    distinguishedCoordinateTerm G I (x + y) = ((g, Units.mk0 _ hne) : G × (GroupPowerFraction G I)ˣ) :=
  orePolynomialFirstTerm_add_same (distinguishedCoordinateNumerator G I)
    (distinguishedCoordinateNumerator_injective G I) hx hy hne

/-- An embedding fixing the distinguished coordinate acts on its first coefficient by the
corresponding embedding of the remaining-coordinate fraction ring. -/
theorem distinguishedCoordinateTerm_map (f : I ↪ J) (x : GroupPowerFraction G (Option I)) :
    distinguishedCoordinateTerm G J (groupPowerFractionMap G (distinguishedCoordinateEmbedding f) x) =
      firstTermMap (G := G) (groupPowerFractionMap G f) (distinguishedCoordinateTerm G I x) := by
  let F := (distinguishedCoordinateTerm G J).comp
    (groupPowerFractionMap G (distinguishedCoordinateEmbedding f)).toMonoidWithZeroHom
  let F' := (firstTermMap (G := G) (groupPowerFractionMap G f)).comp (distinguishedCoordinateTerm G I)
  have heq : F = F' := by
    apply oreFractionTermMap_ext
    intro r
    change distinguishedCoordinateTerm G J (groupAlgebraOreMap
        (coordinateExtend (distinguishedCoordinateEmbedding f)) (coordinateExtend_injective _) (oreFractionNumerator _ r)) =
      firstTermMap (G := G) (groupPowerFractionMap G f) (distinguishedCoordinateTerm G I (oreFractionNumerator _ r))
    rw [groupAlgebraOreMap_numerator]
    unfold distinguishedCoordinateTerm
    rw [oreFractionTermHom_numerator, oreFractionTermHom_numerator]
    change groupAlgebraFirstTerm (distinguishedCoordinateNumerator G J
        (MonoidAlgebra.mapDomainRingHom ℚ (coordinateExtend (distinguishedCoordinateEmbedding f)) r)) = _
    rw [distinguishedCoordinateNumerator_map, groupAlgebraFirstTerm_mapRingHom]
    rfl
  exact DFunLike.congr_fun heq x

end
end HZFormalization
