import HZFormalization.CyclicAugmentationSeries
import HZFormalization.CyclicAugmentationPowers
import HZFormalization.RationalSeriesFiltration
import HZFormalization.ModuleFiltrationCoordinateComplete
import HZFormalization.CentralFiltrationLifting
import HZFormalization.InsertionFreeCover

/-! # Products of formal series for the central base lift -/

namespace HZFormalization

noncomputable section

local notation "S" => CyclicRationalGroupRing

/-- Products of rational formal series carrying the cyclic group-algebra action. -/
abbrev CyclicSeriesProduct (I : Type*) := I → PowerSeries ℚ

@[implicit_reducible]
def cyclicSeriesProductModule (I : Type*) : Module S (CyclicSeriesProduct I) :=
  Module.compHom _ cyclicAugmentationSeriesEvaluation

attribute [local instance] cyclicSeriesProductModule

variable (I : Type*)

@[simp] theorem cyclicSeriesProduct_smul_apply (a : S) (f : CyclicSeriesProduct I) (i : I) :
    (a • f) i = cyclicAugmentationSeriesEvaluation a * f i := rfl

/-- The product is torsion-free for the cyclic algebra. -/
theorem cyclicSeriesProduct_noTorsion (a : S) (ha : a ≠ 0) (f : CyclicSeriesProduct I)
    (h : a • f = 0) : f = 0 := by
  funext i
  have hi := congrFun h i
  change cyclicAugmentationSeriesEvaluation a * f i = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left fun hz =>
    ha (cyclicAugmentationSeriesEvaluation_injective (hz.trans (map_zero _).symm))

/-- The natural embedding of the free module into the product of series. -/
def cyclicSeriesFreeEmbedding : (I →₀ S) →ₗ[S] CyclicSeriesProduct I where
  toFun f i := cyclicAugmentationSeriesEvaluation (f i)
  map_add' f g := funext fun i => map_add cyclicAugmentationSeriesEvaluation (f i) (g i)
  map_smul' a f := funext fun i => map_mul cyclicAugmentationSeriesEvaluation a (f i)

theorem cyclicSeriesFreeEmbedding_injective : Function.Injective (cyclicSeriesFreeEmbedding I) := by
  intro f g h
  apply Finsupp.ext
  intro i
  exact cyclicAugmentationSeriesEvaluation_injective (congrFun h i)

/-- Series with the first `n` coefficients zero at each coordinate. -/
def cyclicSeriesProductFiltration (n : ℕ) : Submodule S (CyclicSeriesProduct I) where
  carrier := {f | ∀ i, f i ∈ rationalSeriesIdeal n}
  zero_mem' := fun _ => Ideal.zero_mem _
  add_mem' hf hg := fun i => Ideal.add_mem _ (hf i) (hg i)
  smul_mem' _ _ hf := fun i => (rationalSeriesIdeal n).mul_mem_left _ (hf i)

theorem cyclicSeriesProductFiltration_antitone : Antitone (cyclicSeriesProductFiltration I) :=
  fun _ _ h _ hf i => rationalSeriesIdeal_antitone h (hf i)

theorem cyclicSeriesProductFiltration_zero : cyclicSeriesProductFiltration I 0 = ⊤ := by
  apply top_unique
  intro f _ i
  exact (mem_rationalSeriesIdeal_iff 0 _).mpr (fun n hn => (Nat.not_lt_zero n hn).elim)

/-- A cyclic group element acts trivially on each associated grade. -/
theorem cyclicSeriesProductFiltration_lower (n : ℕ) (g : Multiplicative ℤ) (f : CyclicSeriesProduct I)
    (hf : f ∈ cyclicSeriesProductFiltration I n) :
    MonoidAlgebra.of ℚ (Multiplicative ℤ) g • f - f ∈ cyclicSeriesProductFiltration I (n + 1) := by
  intro i
  change cyclicAugmentationSeriesEvaluation (MonoidAlgebra.of ℚ (Multiplicative ℤ) g) * f i - f i ∈ _
  rw [show cyclicAugmentationSeriesEvaluation (MonoidAlgebra.of ℚ (Multiplicative ℤ) g) * f i - f i =
    (cyclicAugmentationSeriesEvaluation (MonoidAlgebra.of ℚ (Multiplicative ℤ) g) - 1) * f i from by
      rw [sub_mul, one_mul], rationalSeriesIdeal, Ideal.mem_span_singleton]
  have hmem := hf i
  rw [rationalSeriesIdeal, Ideal.mem_span_singleton] at hmem
  have hdiv : (PowerSeries.X : PowerSeries ℚ) ∣
      cyclicAugmentationSeriesEvaluation (MonoidAlgebra.of ℚ (Multiplicative ℤ) g) - 1 := by
    apply PowerSeries.X_dvd_iff.mpr
    rw [map_sub, cyclicAugmentationSeriesEvaluation_constantCoeff_of, map_one, sub_self]
  obtain ⟨a, ha⟩ := hmem
  obtain ⟨b, hb⟩ := hdiv
  refine ⟨b * a, ?_⟩
  rw [hb, ha, pow_succ]
  ac_rfl

/-- Reconstruction from the initial-coefficient quotients gives the
original product of formal power series. -/
theorem cyclicSeriesProductFiltration_complete :
    Function.Bijective (moduleFiltrationLimitUnit (cyclicSeriesProductFiltration I)
      (cyclicSeriesProductFiltration_antitone I)) := by
  let e : CyclicSeriesProduct I ≃+ (ℕ → I → ℚ) :=
    { toFun := fun f n i => PowerSeries.coeff n (f i)
      invFun := fun a i => PowerSeries.mk (fun n => a n i)
      left_inv := fun f => funext fun i => PowerSeries.ext (fun n => by simp)
      right_inv := fun a => funext fun n => funext fun i => by simp
      map_add' := fun f g => funext fun n => funext fun i => map_add (PowerSeries.coeff n) (f i) (g i) }
  apply moduleFiltrationLimitUnit_bijective_of_coordinates e
  intro n x
  constructor
  · intro hx j hj
    funext i
    exact (mem_rationalSeriesIdeal_iff n _).mp (hx i) j hj
  · intro hx i
    apply (mem_rationalSeriesIdeal_iff n _).mpr
    intro j hj
    exact congrFun (hx j hj) i

/-- The generator of the cyclic augmentation ideal. -/
def cyclicSeriesParameter : S := MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd 1) - 1

/-- A power of the augmentation parameter shifts the filtration exactly. -/
theorem cyclicSeriesProductFiltration_parameter_pow_mem_iff (n k : ℕ) (f : CyclicSeriesProduct I) :
    cyclicSeriesParameter ^ n • f ∈ cyclicSeriesProductFiltration I (k + n) ↔
      f ∈ cyclicSeriesProductFiltration I k := by
  change (∀ i, (cyclicSeriesParameter ^ n • f) i ∈ rationalSeriesIdeal (k + n)) ↔
    ∀ i, f i ∈ rationalSeriesIdeal k
  simp only [cyclicSeriesProduct_smul_apply, map_pow, cyclicSeriesParameter,
    cyclicAugmentationSeriesEvaluation_generator_sub_one, mem_rationalSeriesIdeal_iff]
  constructor
  · intro h i j hj
    rw [← PowerSeries.coeff_X_pow_mul (f i) n j]
    exact h i (j + n) (Nat.add_lt_add_right hj n)
  · intro h i j hj
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hn : n ≤ j
    · rw [if_pos hn]
      exact h i (j - n) (by omega)
    · rw [if_neg hn]

private theorem cyclicSeriesGenerator_zpowers :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  refine ⟨g.toAdd, Multiplicative.toAdd.injective ?_⟩
  simp

private theorem cyclicSeriesFreeEmbedding_mem_one_iff (f : I →₀ S) :
    cyclicSeriesFreeEmbedding I f ∈ cyclicSeriesProductFiltration I 1 ↔
      ∃ g : I →₀ S, cyclicSeriesParameter • g = f := by
  classical
  change (∀ i, cyclicAugmentationSeriesEvaluation (f i) ∈ rationalSeriesIdeal 1) ↔ _
  simp only [rationalSeriesIdeal, pow_one, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
    cyclicAugmentationSeriesEvaluation_constantCoeff]
  have hparam : groupRingAugmentationIdeal ℚ (Multiplicative ℤ) = Ideal.span {cyclicSeriesParameter} :=
    groupRingAugmentationIdeal_eq_span_generator _ cyclicSeriesGenerator_zpowers
  have hdiv (a : S) : groupRingAugmentation ℚ (Multiplicative ℤ) a = 0 ↔ cyclicSeriesParameter ∣ a := by
    change a ∈ groupRingAugmentationIdeal ℚ (Multiplicative ℤ) ↔ _
    rw [hparam, Ideal.mem_span_singleton]
  simp only [hdiv]
  constructor
  · intro hf
    choose g hg using hf
    let g₀ := Finsupp.onFinset f.support (fun i => if i ∈ f.support then g i else 0) (by
      intro i hi
      by_contra hn
      exact hi (if_neg hn))
    refine ⟨g₀, Finsupp.ext fun i => ?_⟩
    change cyclicSeriesParameter * (if i ∈ f.support then g i else 0) = f i
    by_cases hi : i ∈ f.support
    · rw [if_pos hi, ← hg i]
    · rw [if_neg hi, mul_zero, Finsupp.notMem_support_iff.mp hi]
  · rintro ⟨g, rfl⟩ i
    exact ⟨g i, rfl⟩

theorem cyclicSeriesProduct_isScalarTower (T : Type) : IsScalarTower ℚ CyclicRationalGroupRing (CyclicSeriesProduct T) := by
  constructor
  intro q a m
  funext i
  change cyclicAugmentationSeriesEvaluation (q • a) * m i = q • (cyclicAugmentationSeriesEvaluation a * m i)
  rw [Algebra.smul_def q a, map_mul, cyclicAugmentationSeriesEvaluation.map_rat_algebraMap,
    Algebra.smul_def q (cyclicAugmentationSeriesEvaluation a * m i), mul_assoc]


variable {A G E : Type} [Group A] [Group G] [Group E]
variable (aToC : A →* Multiplicative ℤ) {η : G →* E} (hη : IsHZMap η) (ζ : G →* A)

local notation "B" => OreTowerGroupAlgebra OreTowerStage.cyclicBase

@[implicit_reducible, local instance]
private def cyclicBaseModule {U : Type} [AddCommGroup U] [h : Module S U] : Module B U := h

include hη

/-- Every countably generated projective coefficient module embeds in a
complete filtered module giving the cyclic base depth lift. -/
theorem exists_cyclicSeriesProduct_moduleLift {U : Type} [AddCommGroup U] [Module S U]
    [Module.Projective S U] (T : Set U) (hT : T.Countable) (hspan : Submodule.span S T = ⊤) :
    ∃ j : U →ₗ[S] CyclicSeriesProduct T, Function.Injective j ∧
      (∀ u, j u ∈ cyclicSeriesProductFiltration T 1 ↔ ∃ w : U, cyclicSeriesParameter • w = u) ∧
      OreTowerModuleLiftProperty OreTowerStage.cyclicBase aToC η ζ j (Ordinal.omega0 : Ordinal.{v}) := by
  obtain ⟨_, s, p, hps⟩ := exists_split_countable_finsupp T hT hspan
  let j := (cyclicSeriesFreeEmbedding T).comp s
  have hs : Function.Injective s :=
    (show Function.LeftInverse p s from fun x => DFunLike.congr_fun hps x).injective
  refine ⟨j, (cyclicSeriesFreeEmbedding_injective T).comp hs, ?_, ?_⟩
  · intro u
    change cyclicSeriesFreeEmbedding T (s u) ∈ cyclicSeriesProductFiltration T 1 ↔ _
    rw [cyclicSeriesFreeEmbedding_mem_one_iff]
    have hps_apply (x : U) : p (s x) = x := DFunLike.congr_fun hps x
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨p w, ((p.map_smul cyclicSeriesParameter w).symm.trans (congrArg p hw)).trans (hps_apply u)⟩
    · rintro ⟨w, rfl⟩
      exact ⟨s w, (s.map_smul cyclicSeriesParameter w).symm⟩
  let F := cyclicSeriesProductFiltration T
  let hF := cyclicSeriesProductFiltration_antitone T
  apply oreTowerModuleLiftProperty_of_completeFiltration (C := OreTowerStage.cyclicBase)
    j F hF (cyclicSeriesProductFiltration_complete T) Ordinal.omega0
  exact oreTowerModuleLiftProperty_of_centralFiltration (C := OreTowerStage.cyclicBase) hη j F hF
    (cyclicSeriesProductFiltration_zero T) (cyclicSeriesProductFiltration_lower T)

/-- Corollary 6.15 at the cyclic base of the Ore tower. -/
theorem cyclicBase_vectorLiftProperty :
    OreTowerVectorLiftProperty OreTowerStage.cyclicBase aToC η ζ (Ordinal.omega0 : Ordinal.{v}) := by
  apply oreTowerVectorLiftProperty_of_moduleCovers
  intro U _ _ hproj hgen
  letI : Module S U := (inferInstance : Module B U)
  letI : Module.Projective S U := hproj
  obtain ⟨T, hT, hspan⟩ := hgen
  obtain ⟨j, hj, _, hlift⟩ := exists_cyclicSeriesProduct_moduleLift aToC hη ζ T hT hspan
  exact ⟨CyclicSeriesProduct T, inferInstance, cyclicSeriesProductModule T, j, hj, hlift⟩



end

end HZFormalization
