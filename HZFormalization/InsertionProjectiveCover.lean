import HZFormalization.InsertionCoverInjectivity
import HZFormalization.InsertionCoverDegreeZero

/-! # The projective cover and its injective degree-zero map on coinvariants -/

namespace HZFormalization

noncomputable section

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule

variable (C : OreTowerStage.{0})

local notation "φ" => divisionSuccessorAction C.fractionUnits
local notation "S" => MonoidAlgebra ℚ (Multiplicative C.Fraction ⋊[φ] C.carrier)

local instance insertionModuleOverSemidirect (V : Type*) [AddCommGroup V] [Module ℚ V] :
    Module S (InsertionModule C V) := insertionSuccessorModule C V

/-- Lemma 6.13 for a countable spanning set of a projective module, including the injective
map from the normal-factor coinvariants into the degree-zero numerator subspace. -/
theorem exists_insertionProjectiveCover {P : Type*} [AddCommGroup P] [Module ℚ P] [Module S P]
    [IsScalarTower ℚ S P] [Module.Projective S P]
    (T : Set P) (hT : T.Countable) (hspan : Submodule.span S T = ⊤) :
    ∃ _ : Countable T, ∃ (j : P →ₗ[S] InsertionModule C (T →₀ ℚ))
      (j₀ : (P ⧸ normalFactorRelations φ P) →ₗ[ℚ] insertionBaseGrade C (T →₀ ℚ)),
      Function.Injective j ∧ Function.Injective j₀ ∧
      j.range ≤ insertionSuccessorBaseProduct C (T →₀ ℚ) ∧
      (∀ n (hn : 0 < n), j.range ≤ insertionSuccessorPartialProduct C (T →₀ ℚ) n hn) ∧
      ∀ x, (j₀ ((normalFactorRelations φ P).mkQ x)).val = j x 0 := by
  letI : Module (MonoidAlgebra ℚ C.successor.carrier) P := inferInstanceAs (Module S P)
  obtain ⟨hcount, s, p, hps⟩ := exists_split_countable_finsupp T hT hspan
  let j := (insertionFreeCover C T).comp s
  let f := (insertionFreeCoverDegreeZero C T).comp (s.restrictScalars ℚ)
  have hbounds := insertionFreeCover_comp_bounds C T s
  have hf (x : P) : f x ∈ insertionBaseGrade C (T →₀ ℚ) := by
    change insertionFreeCover C T (s x) 0 ∈ insertionBaseGrade C (T →₀ ℚ)
    exact insertionFreeCover_range_le_base C T (LinearMap.mem_range_self _ _)
  let f₀ : P →ₗ[ℚ] insertionBaseGrade C (T →₀ ℚ) :=
    f.codRestrict (insertionBaseGrade C (T →₀ ℚ)) hf
  have hker : f.ker = normalFactorRelations φ P := by
    change ((insertionFreeCoverDegreeZero C T).comp (s.restrictScalars ℚ)).ker = _
    have hbase : (insertionBaseFinsuppEmbedding C T).ker = ⊥ :=
      LinearMap.ker_eq_bot_of_injective (f := insertionBaseFinsuppEmbedding C T)
        (insertionBaseFinsuppEmbedding_injective C T)
    rw [insertionFreeCoverDegreeZero_eq_projection, LinearMap.comp_assoc,
      LinearMap.ker_comp_of_ker_eq_bot _ hbase]
    exact normalFactorFreeProjection_comp_split_ker φ T s p hps
  have hker₀ : f₀.ker = normalFactorRelations φ P := by
    rw [← hker]
    ext x
    change f₀ x = 0 ↔ f x = 0
    exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  have hle : normalFactorRelations φ P ≤ f₀.ker := hker₀.ge
  let j₀ : (P ⧸ normalFactorRelations φ P) →ₗ[ℚ] insertionBaseGrade C (T →₀ ℚ) :=
    { QuotientAddGroup.lift (normalFactorRelations φ P).toAddSubgroup f₀.toAddMonoidHom hle with
      map_smul' := by
        intro a q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (normalFactorRelations φ P) q
        exact f₀.map_smul a x }
  have hj₀ : Function.Injective j₀ := by
    apply (injective_iff_map_eq_zero j₀).mpr
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (normalFactorRelations φ P) q
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← hker₀]
    exact hq
  have hs : Function.Injective s :=
    (show Function.LeftInverse p s from fun u => DFunLike.congr_fun hps u).injective
  exact ⟨hcount, j, j₀, (insertionFreeCover_injective C T).comp hs, hj₀, hbounds.1, hbounds.2, fun _ => rfl⟩

end
end HZFormalization
