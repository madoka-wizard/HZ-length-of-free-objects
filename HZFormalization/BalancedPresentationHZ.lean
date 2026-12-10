import HZFormalization.BalancedCentral
import HZFormalization.BalancedPresentation
import HZFormalization.HopfFormula
import HZFormalization.TransgressionNaturality

/-! # Adjoining a balanced system preserves the HZ class -/

universe u v

namespace HZFormalization.BalancedPresentation

variable {G J : Type u}

/-- The exponent homomorphism on the new variables of the enlarged free presentation. -/
noncomputable def variableExponents :
    FreeGroup (G ⊕ J) →* Multiplicative (J →₀ ℤ) :=
  FreeGroup.lift (Sum.elim (fun _ => 1) (fun j => Multiplicative.ofAdd (Finsupp.single j 1)))

@[simp] theorem variableExponents_oldGenerator (g : G) :
    variableExponents (oldGenerator (J := J) g) = 1 := by
  simp [variableExponents, oldGenerator]

@[simp] theorem variableExponents_newGenerator (j : J) :
    variableExponents (newGenerator (G := G) j) = Multiplicative.ofAdd (Finsupp.single j 1) := by
  simp [variableExponents, newGenerator]

@[simp] theorem variableExponents_baseInclusion (x : FreeGroup G) :
    variableExponents (baseInclusion (J := J) x) = 1 := by
  have h : (variableExponents (G := G) (J := J)).comp baseInclusion = 1 := by
    apply FreeGroup.ext_hom
    intro g
    change variableExponents (baseInclusion (FreeGroup.of g)) = 1
    simp
  exact DFunLike.congr_fun h x

@[simp] theorem variableExponents_freeWord (w : EquationWord G J) (j : J) :
    (variableExponents (freeWord w)).toAdd j = w.exponent j := by
  classical
  rw [map_freeWord]
  induction w with
  | nil => rfl
  | cons letter word ih =>
    change (((letter.mapCoefficients (variableExponents ∘ oldGenerator)).eval
      (variableExponents ∘ newGenerator)).toAdd +
      ((EquationWord.mapCoefficients (variableExponents ∘ oldGenerator) word).eval
        (variableExponents ∘ newGenerator)).toAdd) j =
      letter.exponent j + EquationWord.exponent j word
    rw [Finsupp.add_apply, ih]
    congr 1
    cases letter <;> simp [EquationLetter.eval, EquationLetter.mapCoefficients,
      EquationLetter.exponent, Finsupp.single_apply, apply_ite]

variable [Group G] (S : BalancedSystem G J)

omit [Group G] in
@[simp] theorem variableExponents_equationRelator (j : J) :
    variableExponents (equationRelator S j) = Multiplicative.ofAdd (Finsupp.single j 1) := by
  have h : (variableExponents (freeWord (S.rhs j))).toAdd = 0 := Finsupp.ext fun i => by
    rw [variableExponents_freeWord, S.balanced]
    rfl
  rw [equationRelator, map_mul, map_inv, variableExponents_newGenerator]
  change Multiplicative.ofAdd (Finsupp.single j 1 + -(variableExponents (freeWord (S.rhs j))).toAdd) = _
  rw [h, neg_zero, add_zero]

variable {K : Type v} [Group K]

private theorem map_variableValue_isSolution (a : Adjoined S →* K) :
    (S.mapCoefficients (a.comp (unit S))).IsSolution (a ∘ variableValue S) := by
  have hs := (variableValue_isSolution S).mapCoefficients a
  rwa [BalancedSystem.mapCoefficients_comp] at hs

/-- Maps into a group with unique solutions extend uniquely across a balanced presentation. -/
theorem hom_restrict_bijective (hK : HasUniqueBalancedSolutions.{v, u} K) :
    Function.Bijective (fun a : Adjoined S →* K => a.comp (unit S)) := by
  constructor
  · intro a b h
    change a.comp (unit S) = b.comp (unit S) at h
    apply hom_ext S h
    have ha := map_variableValue_isSolution S a
    have hb := map_variableValue_isSolution S b
    rw [← h] at hb
    obtain ⟨x, _, hx⟩ := hK J (S.mapCoefficients (a.comp (unit S)))
    exact fun j => congrFun ((hx _ ha).trans (hx _ hb).symm) j
  · intro a
    obtain ⟨x, hx, _⟩ := hK J (S.mapCoefficients a)
    exact ⟨lift S a x hx, MonoidHom.ext fun g => lift_unit S a x hx g⟩

private theorem abelian_hasUniqueBalancedSolutions (A : Type v) [CommGroup A] :
    HasUniqueBalancedSolutions.{v, u} A := by
  intro I system
  have heval (j : I) (x : I → A) : (system.rhs j).eval x = (system.rhs j).eval (fun _ => 1) := by
    simpa using (system.rhs j).eval_mul_center_of_exponent_eq_zero (system.balanced j)
      (fun i => ⟨x i, Subgroup.mem_center_iff.mpr fun a => mul_comm a (x i)⟩) (fun _ => 1)
  exact ⟨fun j => (system.rhs j).eval (fun _ => 1), fun j => (heval j _).symm,
    fun x hx => funext fun j => (hx j).trans (heval j x)⟩

theorem abelianization_unit_bijective : Function.Bijective (Abelianization.map (unit S)) := by
  obtain ⟨a, ha⟩ := (hom_restrict_bijective S (abelian_hasUniqueBalancedSolutions (Abelianization G))).2
    (Abelianization.of : G →* Abelianization G)
  let b : Abelianization (Adjoined S) →* Abelianization G := Abelianization.lift a
  have hleft : Function.LeftInverse b (Abelianization.map (unit S)) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) x
    exact DFunLike.congr_fun ha g
  have hright : Function.RightInverse b (Abelianization.map (unit S)) := by
    have heq : ((Abelianization.map (unit S)).comp b).comp Abelianization.of = Abelianization.of := by
      apply (hom_restrict_bijective S (abelian_hasUniqueBalancedSolutions (Abelianization (Adjoined S)))).1
      ext g
      change Abelianization.map (unit S) (b (Abelianization.map (unit S) (Abelianization.of g))) = _
      rw [hleft]
      rfl
    intro x
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (commutator (Adjoined S)) x
    exact DFunLike.congr_fun heq p
  exact ⟨hleft.injective, hright.surjective⟩

private def oldRelationsMap :
    RelativeAbelianization (baseEval G).ker →* RelativeAbelianization (presentation S).ker :=
  RelativeAbelianization.map baseInclusion (ker_le_comap_of_square
    (baseEval G) (presentation S) baseInclusion (unit S) (unit_comp_baseEval S).symm)

private def equationRelation (j : J) : (presentation S).ker :=
  ⟨equationRelator S j, (presentation_ker S).ge (equationRelator_mem S j)⟩

private noncomputable def equationRelationsMap :
    Multiplicative (J →₀ ℤ) →* RelativeAbelianization (presentation S).ker :=
  (Finsupp.liftAddHom (fun j =>
    zmultiplesHom _ (Additive.ofMul (RelativeAbelianization.of _ (equationRelation S j))))).toMultiplicative

@[simp] private theorem equationRelationsMap_single (j : J) (n : ℤ) :
    equationRelationsMap S (Multiplicative.ofAdd (Finsupp.single j n)) =
      RelativeAbelianization.of _ (equationRelation S j) ^ n := by
  change Finsupp.liftAddHom (fun i =>
    zmultiplesHom _ (Additive.ofMul (RelativeAbelianization.of _ (equationRelation S i))))
      (Finsupp.single j n) = n • Additive.ofMul (RelativeAbelianization.of _ (equationRelation S j))
  exact Finsupp.liftAddHom_apply_single _ _ _

private noncomputable def relationExponents :
    RelativeAbelianization (presentation S).ker →* Multiplicative (J →₀ ℤ) :=
  RelativeAbelianization.lift (variableExponents.comp (presentation S).ker.subtype) (by
    intro g n
    change variableExponents (g * n.val * g⁻¹) = variableExponents n.val
    simp)

private theorem relationExponents_oldRelationsMap (x : RelativeAbelianization (baseEval G).ker) :
    relationExponents S (oldRelationsMap S x) = 1 := by
  obtain ⟨x, rfl⟩ := RelativeAbelianization.of_surjective _ x
  exact variableExponents_baseInclusion x.val

private theorem relationExponents_equationRelationsMap (w : J →₀ ℤ) :
    relationExponents S (equationRelationsMap S (Multiplicative.ofAdd w)) = Multiplicative.ofAdd w := by
  induction w using Finsupp.induction_linear with
  | zero => exact ((relationExponents S).comp (equationRelationsMap S)).map_one
  | add w z hw hz =>
    change relationExponents S (equationRelationsMap S (Multiplicative.ofAdd w * Multiplicative.ofAdd z)) =
      Multiplicative.ofAdd w * Multiplicative.ofAdd z
    rw [map_mul, map_mul, hw, hz]
  | single j n =>
    rw [equationRelationsMap_single, map_zpow]
    have h : relationExponents S (RelativeAbelianization.of _ (equationRelation S j)) =
        Multiplicative.ofAdd (Finsupp.single j 1) := variableExponents_equationRelator S j
    rw [h]
    change Multiplicative.ofAdd (n • Finsupp.single j (1 : ℤ)) = _
    congr 1
    rw [Finsupp.smul_single, zsmul_eq_mul, mul_one]
    rfl

private theorem relationsMap_decompose (y : RelativeAbelianization (presentation S).ker) :
    ∃ (x : RelativeAbelianization (baseEval G).ker) (w : Multiplicative (J →₀ ℤ)),
      oldRelationsMap S x * equationRelationsMap S w = y := by
  let N := (presentation S).ker
  let K := (oldRelationsMap S).range ⊔ (equationRelationsMap S).range
  let P := (K.comap (RelativeAbelianization.of N)).map N.subtype
  haveI : P.Normal := ⟨by
    rintro _ ⟨n, hn, rfl⟩ g
    refine ⟨RelativeAbelianization.conjugate N g n, ?_, rfl⟩
    change RelativeAbelianization.of N (RelativeAbelianization.conjugate N g n) ∈ K
    rwa [RelativeAbelianization.of_conjugate]⟩
  have hNP : N ≤ P := by
    rw [show N = relations S from presentation_ker S]
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨r, hr, rfl⟩ | ⟨j, rfl⟩)
    · let x : (baseEval G).ker := ⟨r, hr⟩
      let n := RelativeAbelianization.subgroupMap baseInclusion
        (ker_le_comap_of_square (baseEval G) (presentation S) baseInclusion (unit S)
          (unit_comp_baseEval S).symm) x
      exact ⟨n, Subgroup.mem_sup_left ⟨RelativeAbelianization.of _ x, rfl⟩, rfl⟩
    · refine ⟨equationRelation S j, Subgroup.mem_sup_right ⟨Multiplicative.ofAdd (Finsupp.single j 1), ?_⟩, rfl⟩
      rw [equationRelationsMap_single, zpow_one]
  obtain ⟨n, rfl⟩ := RelativeAbelianization.of_surjective N y
  obtain ⟨n', hn', heq⟩ := hNP n.property
  have hn : n' = n := Subtype.ext heq
  subst n'
  have hk : RelativeAbelianization.of N n ∈ K := hn'
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, hy⟩ := Subgroup.mem_sup.mp hk
  exact ⟨x, w, hy⟩

private theorem relation_in_oldRelationsMap (n : (presentation S).ker)
    (hn : Abelianization.of n.val = 1) :
    ∃ x, oldRelationsMap S x = RelativeAbelianization.of _ n := by
  obtain ⟨x, w, h⟩ := relationsMap_decompose S (RelativeAbelianization.of _ n)
  have he : variableExponents (J := J) n.val = 1 := by
    have h' := congrArg (Abelianization.lift variableExponents) hn
    exact h'.trans (map_one _)
  have hw := congrArg (relationExponents S) h
  rw [map_mul, relationExponents_oldRelationsMap, one_mul] at hw
  have hw' : relationExponents S (equationRelationsMap S w) = w :=
    relationExponents_equationRelationsMap S w.toAdd
  rw [hw'] at hw
  change w = variableExponents n.val at hw
  rw [hw, he, map_one, mul_one] at h
  exact ⟨x, h⟩

private def baseRetraction : FreeGroup (G ⊕ J) →* FreeGroup G :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))

omit [Group G] in
@[simp] private theorem baseRetraction_baseInclusion (r : FreeGroup G) :
    baseRetraction (baseInclusion (J := J) r) = r := by
  have h : baseRetraction.comp (baseInclusion (G := G) (J := J)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro g
    simp [baseRetraction, oldGenerator]
  exact DFunLike.congr_fun h r

private theorem relativeAbelianizationToHomology_eq_zero_iff {X A : Type u} [Group A]
    (q : FreeGroup X →* A) (n : q.ker) :
    relativeAbelianizationToHomology q (Additive.ofMul (RelativeAbelianization.of q.ker n)) = 0 ↔
      Abelianization.of n.val = 1 := by
  let e := integralH1EquivAbelianization (FreeGroup X)
  constructor
  · intro h
    have he := congrArg e h
    rw [relativeAbelianizationToHomology_of, map_zero] at he
    exact he
  · intro h
    apply e.injective
    rw [relativeAbelianizationToHomology_of, map_zero]
    exact h

theorem integralHomologyMap_unit_two_surjective :
    Function.Surjective (integralHomologyMap (unit S) 2) := by
  intro z
  let p := presentation S
  let q := baseEval G
  let hp := presentation_surjective S
  let hq := baseEval_surjective (G := G)
  obtain ⟨n, hn⟩ := RelativeAbelianization.of_surjective p.ker (integralTransgression p hp z).toMul
  have hna : Additive.ofMul (RelativeAbelianization.of p.ker n) = integralTransgression p hp z := hn
  have hnab : Abelianization.of n.val = 1 := by
    apply (relativeAbelianizationToHomology_eq_zero_iff p n).mp
    rw [hna]
    exact (exact_transgression_relativeAbelianizationToHomology p hp).apply_apply_eq_zero z
  obtain ⟨x, hx⟩ := relation_in_oldRelationsMap S n hnab
  obtain ⟨r, rfl⟩ := RelativeAbelianization.of_surjective q.ker x
  have hx' : Additive.ofMul (oldRelationsMap S (RelativeAbelianization.of q.ker r)) =
      integralTransgression p hp z := hx.trans hn
  have hrel : relativeAbelianizationToHomology q (Additive.ofMul (RelativeAbelianization.of q.ker r)) = 0 := by
    apply (relativeAbelianizationToHomology_eq_zero_iff q r).mpr
    let m := RelativeAbelianization.subgroupMap baseInclusion
      (ker_le_comap_of_square q p baseInclusion (unit S) (unit_comp_baseEval S).symm) r
    have hr : Abelianization.of (baseInclusion (J := J) r.val) = 1 := by
      apply (relativeAbelianizationToHomology_eq_zero_iff p m).mp
      change relativeAbelianizationToHomology p
        (Additive.ofMul (oldRelationsMap S (RelativeAbelianization.of q.ker r))) = 0
      rw [hx']
      exact (exact_transgression_relativeAbelianizationToHomology p hp).apply_apply_eq_zero z
    simpa [Abelianization.map_of] using congrArg (Abelianization.map baseRetraction) hr
  obtain ⟨y, hy⟩ := (exact_transgression_relativeAbelianizationToHomology q hq _).mp hrel
  refine ⟨y, integralTransgression_injective_of_free_presentation p hp ?_⟩
  rw [integralTransgression_natural q p baseInclusion (unit S) (unit_comp_baseEval S).symm hq hp, hy]
  exact hx'

/-- Freely adjoining a solution of a balanced system induces an HZ-map. -/
theorem isHZMap_unit : IsHZMap (unit S) :=
  (isHZMap_iff_abelianization _).mpr ⟨abelianization_unit_bijective S, integralHomologyMap_unit_two_surjective S⟩

end HZFormalization.BalancedPresentation
