import HZFormalization.RationalOreTower

/-! # Coordinate embeddings of rational group-algebra Ore fractions -/

namespace HZFormalization

open scoped nonZeroDivisors
open OreLocalization

noncomputable section

private theorem commute_groupAlgebra_map {G H K : Type*} [Group G] [Group H] [Group K] (f : G →* K) (g : H →* K)
    (h : ∀ x y, Commute (f x) (g y)) (r : MonoidAlgebra ℚ G) (s : MonoidAlgebra ℚ H) :
    Commute (MonoidAlgebra.mapDomainAlgHom ℚ ℚ f r) (MonoidAlgebra.mapDomainAlgHom ℚ ℚ g s) := by
  induction r using MonoidAlgebra.induction_on with
  | hM x =>
    induction s using MonoidAlgebra.induction_on with
    | hM y =>
      simpa only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.mapDomain_single] using (h x y).map (MonoidAlgebra.of ℚ K)
    | hadd s t hs ht => simpa only [map_add] using hs.add_right ht
    | hsmul q s hs => simpa only [map_smul] using hs.smul_right q
  | hadd r t hr ht => simpa only [map_add] using hr.add_left ht
  | hsmul q r hr => simpa only [map_smul] using hr.smul_left q

section OreMap

variable {G H K : Type*} [Group G] [Group H] [Group K]
  [NoZeroDivisors (MonoidAlgebra ℚ G)] [NoZeroDivisors (MonoidAlgebra ℚ H)]
  [NoZeroDivisors (MonoidAlgebra ℚ K)]
  [OreSet (MonoidAlgebra ℚ G)⁰] [OreSet (MonoidAlgebra ℚ H)⁰] [OreSet (MonoidAlgebra ℚ K)⁰]

/-- An injective group homomorphism induces a map of rational Ore fraction rings. -/
def groupAlgebraOreMap (f : G →* H) (hf : Function.Injective f) :
    GroupAlgebraOreDivisionRing G →+* GroupAlgebraOreDivisionRing H :=
  oreFractionLift ((oreFractionNumerator _).comp (MonoidAlgebra.mapDomainRingHom ℚ f))
    (oreFractionNumerator_injective.comp (MonoidAlgebra.mapDomain_injective hf))

theorem groupAlgebraOreMap_injective (f : G →* H) (hf : Function.Injective f) :
    Function.Injective (groupAlgebraOreMap f hf) := (groupAlgebraOreMap f hf).injective

@[simp] theorem groupAlgebraOreMap_numerator (f : G →* H) (hf : Function.Injective f)
    (r : MonoidAlgebra ℚ G) :
    groupAlgebraOreMap f hf (oreFractionNumerator _ r) =
      oreFractionNumerator _ (MonoidAlgebra.mapDomainRingHom ℚ f r) :=
  oreFractionLift_numerator _ _ r

@[simp] theorem groupAlgebraOreMap_unit (f : G →* H) (hf : Function.Injective f) (g : G) :
    Units.map (groupAlgebraOreMap f hf).toMonoidHom (groupAlgebraOreUnit G g) =
      groupAlgebraOreUnit H (f g) := by
  apply Units.ext
  change groupAlgebraOreMap f hf (oreFractionNumerator _ (MonoidAlgebra.single g 1)) =
    oreFractionNumerator _ (MonoidAlgebra.single (f g) 1)
  simp only [groupAlgebraOreMap_numerator, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single]

@[simp] theorem groupAlgebraOreMap_id :
    groupAlgebraOreMap (MonoidHom.id G) Function.injective_id = RingHom.id _ := by
  apply oreFraction_ringHom_ext
  intro r
  simp only [groupAlgebraOreMap_numerator, MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply]

theorem groupAlgebraOreMap_comp (f : G →* H) (hf : Function.Injective f)
    (g : H →* K) (hg : Function.Injective g) :
    groupAlgebraOreMap (g.comp f) (hg.comp hf) =
      (groupAlgebraOreMap g hg).comp (groupAlgebraOreMap f hf) := by
  apply oreFraction_ringHom_ext
  intro r
  simp only [RingHom.comp_apply, groupAlgebraOreMap_numerator, MonoidAlgebra.mapDomainRingHom_comp]

private theorem oreDiv_eq_inv_mul_numerator {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    [OreSet R⁰] (r : R) (s : R⁰) :
    r /ₒ s = (oreFractionNumerator R (s : R))⁻¹ * oreFractionNumerator R r := by
  have hs : oreFractionNumerator R (s : R) ≠ 0 := by
    intro h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
      (oreFractionNumerator_injective (h.trans (map_zero (oreFractionNumerator R)).symm))
  exact (eq_inv_mul_iff_mul_eq₀ hs).mpr OreLocalization.mul_cancel

/-- The Ore fraction maps have commuting images when the group homomorphisms do. -/
theorem commute_groupAlgebraOreMap (f : G →* K) (hf : Function.Injective f)
    (g : H →* K) (hg : Function.Injective g) (h : ∀ x y, Commute (f x) (g y))
    (x : GroupAlgebraOreDivisionRing G) (y : GroupAlgebraOreDivisionRing H) :
    Commute (groupAlgebraOreMap f hf x) (groupAlgebraOreMap g hg y) := by
  have hnum (r : MonoidAlgebra ℚ G) (s : MonoidAlgebra ℚ H) :
      Commute (groupAlgebraOreMap f hf (oreFractionNumerator _ r))
        (groupAlgebraOreMap g hg (oreFractionNumerator _ s)) := by
    rw [groupAlgebraOreMap_numerator, groupAlgebraOreMap_numerator]
    exact (commute_groupAlgebra_map f g h r s).map (oreFractionNumerator _)
  induction x using OreLocalization.ind with
  | _ r s =>
    induction y using OreLocalization.ind with
    | _ t u =>
      rw [oreDiv_eq_inv_mul_numerator r s, oreDiv_eq_inv_mul_numerator t u, map_mul, map_mul,
        map_inv₀, map_inv₀]
      exact ((hnum s u).inv_left₀.inv_right₀.mul_right (hnum s t).inv_left₀).mul_left
        ((hnum r u).inv_right₀.mul_right (hnum r t))

end OreMap

section Coordinate

variable {G I J L : Type*} [Group G]

/-- Extend a group tuple by the identity outside the chosen coordinates. -/
def coordinateExtend (f : I ↪ J) : (I → G) →* (J → G) where
  toFun x := Function.extend f x 1
  map_one' := by
    funext j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      simp only [f.injective.extend_apply, Pi.one_apply]
    · exact Function.extend_apply' _ _ _ hj
  map_mul' x y := by
    funext j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      simp only [Pi.mul_apply, f.injective.extend_apply]
    · simp only [Pi.mul_apply, Function.extend_apply' _ _ _ hj, Pi.one_apply, mul_one]

@[simp] theorem coordinateExtend_apply (f : I ↪ J) (x : I → G) (i : I) :
    coordinateExtend f x (f i) = x i := f.injective.extend_apply x 1 i

theorem coordinateExtend_apply_of_not_mem (f : I ↪ J) (x : I → G) {j : J}
    (hj : j ∉ Set.range f) : coordinateExtend f x j = 1 :=
  Function.extend_apply' x (1 : J → G) j hj

theorem coordinateExtend_injective (f : I ↪ J) :
    Function.Injective (coordinateExtend (G := G) f) :=
  Function.extend_injective f.injective (1 : J → G)

@[simp] theorem coordinateExtend_refl :
    coordinateExtend (G := G) (Function.Embedding.refl I) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  exact Function.extend_id x (1 : I → G)

theorem coordinateExtend_trans (f : I ↪ J) (g : J ↪ L) :
    coordinateExtend (G := G) (f.trans g) = (coordinateExtend g).comp (coordinateExtend f) := by
  apply MonoidHom.ext
  intro x
  exact f.injective.extend_comp g.injective x (1 : L → G)

theorem commute_coordinateExtend (f : I ↪ L) (g : J ↪ L)
    (h : Disjoint (Set.range f) (Set.range g)) (x : I → G) (y : J → G) :
    Commute (coordinateExtend f x) (coordinateExtend g y) := by
  change coordinateExtend f x * coordinateExtend g y = coordinateExtend g y * coordinateExtend f x
  funext l
  simp only [Pi.mul_apply]
  by_cases hf : l ∈ Set.range f
  · rw [coordinateExtend_apply_of_not_mem g y (Set.disjoint_left.mp h hf), mul_one, one_mul]
  · rw [coordinateExtend_apply_of_not_mem f x hf, mul_one, one_mul]

theorem coordinateExtend_mulSingle [DecidableEq I] [DecidableEq J] (f : I ↪ J) (i : I) (x : G) :
    coordinateExtend f (Pi.mulSingle i x) = Pi.mulSingle (f i) x := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hj
    rw [coordinateExtend_apply]
    by_cases hk : k = i
    · subst k
      simp only [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne (fun h => hk (f.injective h))]
  · rw [coordinateExtend_apply_of_not_mem _ _ hj,
      Pi.mulSingle_eq_of_ne (fun h => hj ⟨i, h.symm⟩)]

theorem commute_mulSingle_coordinateExtend [DecidableEq J] (f : I ↪ J) {j : J}
    (hj : j ∉ Set.range f) (x : G) (y : I → G) :
    Commute (Pi.mulSingle j x) (coordinateExtend f y) := by
  change Pi.mulSingle j x * coordinateExtend f y = coordinateExtend f y * Pi.mulSingle j x
  funext k
  simp only [Pi.mul_apply]
  by_cases hk : k = j
  · subst k
    rw [coordinateExtend_apply_of_not_mem f y hj, mul_one, one_mul]
  · rw [Pi.mulSingle_eq_of_ne hk, mul_one, one_mul]

theorem commute_mulSingle_of_ne [DecidableEq I] {i j : I} (hij : i ≠ j) (x y : G) :
    Commute (Pi.mulSingle (M := fun _ : I => G) i x) (Pi.mulSingle j y) := by
  change Pi.mulSingle (M := fun _ : I => G) i x * Pi.mulSingle j y =
    Pi.mulSingle j y * Pi.mulSingle i x
  funext k
  simp only [Pi.mul_apply]
  by_cases hk : k = i
  · subst k
    rw [Pi.mulSingle_eq_of_ne hij, mul_one, one_mul]
  · rw [Pi.mulSingle_eq_of_ne hk, mul_one, one_mul]

end Coordinate

section PowerFraction

variable (G : Type*) [Group G] [IsSolvable G] [UniqueProds G]

/-- The selected left Ore instance for a group power. -/
@[implicit_reducible]
def groupPowerOreSet (I : Type*) : OreSet (MonoidAlgebra ℚ (I → G))⁰ :=
  Classical.choice (groupAlgebra_twoSidedOre_of_solvable_power I G).1

attribute [local instance] groupPowerOreSet

/-- The fraction ring of the rational group algebra on tuples indexed by `I`. -/
abbrev GroupPowerFraction (I : Type*) := GroupAlgebraOreDivisionRing (I → G)

variable {I J L : Type*}

/-- The fraction ring map induced by an injection of coordinates. -/
def groupPowerFractionMap (f : I ↪ J) : GroupPowerFraction G I →+* GroupPowerFraction G J :=
  groupAlgebraOreMap (coordinateExtend f) (coordinateExtend_injective f)

/-- The coordinate embedding as a rational algebra map. -/
def groupPowerFractionAlgHom (f : I ↪ J) :
    GroupPowerFraction G I →ₐ[ℚ] GroupPowerFraction G J :=
  { groupPowerFractionMap G f with commutes' := (groupPowerFractionMap G f).map_rat_algebraMap }

theorem groupPowerFractionMap_injective (f : I ↪ J) :
    Function.Injective (groupPowerFractionMap G f) := (groupPowerFractionMap G f).injective

@[simp] theorem groupPowerFractionMap_refl :
    groupPowerFractionMap G (Function.Embedding.refl I) = RingHom.id _ := by
  unfold groupPowerFractionMap
  convert groupAlgebraOreMap_id (G := I → G) using 2
  exact coordinateExtend_refl

theorem groupPowerFractionMap_trans (f : I ↪ J) (g : J ↪ L) :
    groupPowerFractionMap G (f.trans g) = (groupPowerFractionMap G g).comp (groupPowerFractionMap G f) := by
  unfold groupPowerFractionMap
  rw [← groupAlgebraOreMap_comp]
  congr 1
  exact coordinateExtend_trans f g

@[simp] theorem groupPowerFractionMap_unit (f : I ↪ J) (x : I → G) :
    Units.map (groupPowerFractionMap G f).toMonoidHom (groupAlgebraOreUnit (I → G) x) =
      groupAlgebraOreUnit (J → G) (coordinateExtend f x) :=
  groupAlgebraOreMap_unit _ _ x

theorem commute_groupPowerFractionMap (f : I ↪ L) (g : J ↪ L)
    (h : Disjoint (Set.range f) (Set.range g)) (x : GroupPowerFraction G I)
    (y : GroupPowerFraction G J) :
    Commute (groupPowerFractionMap G f x) (groupPowerFractionMap G g y) :=
  commute_groupAlgebraOreMap _ _ _ _ (commute_coordinateExtend f g h) x y

variable [OreSet (MonoidAlgebra ℚ G)⁰] [DecidableEq I]

/-- Insert a fraction at one coordinate of the power. -/
def groupPowerFractionPointMap (i : I) : GroupAlgebraOreDivisionRing G →+* GroupPowerFraction G I :=
  groupAlgebraOreMap (MonoidHom.mulSingle (fun _ : I => G) i) (Pi.mulSingle_injective (M := fun _ : I => G) i)

/-- Insertion at a single coordinate as a rational algebra map. -/
def groupPowerFractionPointAlgHom (i : I) :
    GroupAlgebraOreDivisionRing G →ₐ[ℚ] GroupPowerFraction G I :=
  { groupPowerFractionPointMap G i with
    commutes' := (groupPowerFractionPointMap G i).map_rat_algebraMap }

@[simp] theorem groupPowerFractionPointMap_unit (i : I) (g : G) :
    Units.map (groupPowerFractionPointMap G i).toMonoidHom (groupAlgebraOreUnit G g) =
      groupAlgebraOreUnit (I → G) (Pi.mulSingle i g) :=
  groupAlgebraOreMap_unit _ _ g

@[simp] theorem groupPowerFractionMap_pointMap [DecidableEq J] (f : I ↪ J) (i : I) :
    (groupPowerFractionMap G f).comp (groupPowerFractionPointMap G i) =
      groupPowerFractionPointMap G (f i) := by
  unfold groupPowerFractionMap groupPowerFractionPointMap
  rw [← groupAlgebraOreMap_comp]
  congr 1
  apply MonoidHom.ext
  exact fun x => coordinateExtend_mulSingle f i x

theorem commute_groupPowerFractionPointMap_map (f : J ↪ I) {i : I} (hi : i ∉ Set.range f)
    (x : GroupAlgebraOreDivisionRing G) (y : GroupPowerFraction G J) :
    Commute (groupPowerFractionPointMap G i x) (groupPowerFractionMap G f y) :=
  commute_groupAlgebraOreMap _ _ _ _ (commute_mulSingle_coordinateExtend f hi) x y

theorem commute_groupPowerFractionPointMap_of_ne {i j : I} (hij : i ≠ j)
    (x y : GroupAlgebraOreDivisionRing G) :
    Commute (groupPowerFractionPointMap G i x) (groupPowerFractionPointMap G j y) :=
  commute_groupAlgebraOreMap _ _ _ _ (commute_mulSingle_of_ne hij) x y

end PowerFraction

namespace OreTowerStage

attribute [local instance] oreSet

/-- Insert a stage's fraction at the coordinate used by the insertion operator. -/
def fractionCoordinate (C : OreTowerStage) {I : Type*} [DecidableEq I] (i : I) :
    C.Fraction →ₐ[ℚ] GroupPowerFraction C.carrier I :=
  groupPowerFractionPointAlgHom C.carrier i

end OreTowerStage
end
end HZFormalization
