import HZFormalization.BalancedFlattening
import HZFormalization.BalancedLocality
import HZFormalization.BalancedCountable

/-! # Constructing integral homological localization -/

universe u

namespace HZFormalization

variable (G : Type u) [Group G]

/-- The simultaneous system with one disjoint block per countable system. -/
noncomputable def allCountableSystems : BalancedSystem G (BalancedSystem G ℕ × ℕ) where
  rhs := fun (S, i) => (S.rhs i).mapVariables (fun j => (S, j))
  balanced := by
    rintro ⟨S, i⟩ j
    exact EquationWord.balanced_mapVariables _ (fun _ _ h => congrArg Prod.snd h) (S.rhs i) (S.balanced i) j

/-- The relative presentation adjoining all countable systems over the source. -/
noncomputable abbrev CountableBalancedAdjoined := BalancedPresentation.Adjoined (allCountableSystems G)

/-- An index at which the series of the simultaneous presentation stabilizes. -/
noncomputable def balancedStableStage : Ordinal.{u} :=
  (exists_lowerCentral_stable (CountableBalancedAdjoined G)).choose

/-- The quotient of the simultaneous presentation by its stable lower central term. -/
noncomputable abbrev LocalizationGroup :=
  CountableBalancedAdjoined G ⧸ lowerCentral (CountableBalancedAdjoined G) (balancedStableStage G)

/-- The projection that kills the stable term. -/
noncomputable def balancedStableProjection : CountableBalancedAdjoined G →* LocalizationGroup G :=
  QuotientGroup.mk' _

/-- The canonical map from the original group into the constructed localization. -/
noncomputable def localizationUnit : G →* LocalizationGroup G :=
  (balancedStableProjection G).comp (BalancedPresentation.unit (allCountableSystems G))

theorem localizationUnit_isHZMap : IsHZMap (localizationUnit G) := by
  have hs := (exists_lowerCentral_stable (CountableBalancedAdjoined G)).choose_spec
  change balancedStableStage G ≠ 0 ∧
    lowerCentral (CountableBalancedAdjoined G) (Order.succ (balancedStableStage G)) =
      lowerCentral (CountableBalancedAdjoined G) (balancedStableStage G) at hs
  have hp : IsHZMap (balancedStableProjection G) := by
    apply (isHZMap_quotient_iff _).mpr
    rw [← lowerCentral_succ _ _ hs.1]
    exact hs.2
  exact hp.comp (BalancedPresentation.isHZMap_unit _)

theorem localizationGroup_transfinitelyNilpotent : TransfinitelyNilpotent (LocalizationGroup G) :=
  ⟨balancedStableStage G, (exists_lowerCentral_stable (CountableBalancedAdjoined G)).choose_spec.1,
    lowerCentral_quotient_stage_eq_bot _⟩

theorem allCountableSystems_solution (S : BalancedSystem G ℕ) :
    ∃ x : ℕ → LocalizationGroup G, (S.mapCoefficients (localizationUnit G)).IsSolution x := by
  let T := allCountableSystems G
  let p := balancedStableProjection G
  let y := p ∘ BalancedPresentation.variableValue T
  have hy := (BalancedPresentation.variableValue_isSolution T).mapCoefficients p
  rw [BalancedSystem.mapCoefficients_comp] at hy
  refine ⟨fun i => y (S, i), fun i => ?_⟩
  have h := hy (S, i)
  change y (S, i) = (((S.rhs i).mapVariables (fun j => (S, j))).mapCoefficients (localizationUnit G)).eval y at h
  rwa [← EquationWord.mapVariables_mapCoefficients, EquationWord.eval_mapVariables] at h

/-- All balanced systems over the constructed target have unique solutions. -/
theorem localizationGroup_hasUniqueBalancedSolutions :
    HasUniqueBalancedSolutions.{u, u} (LocalizationGroup G) := by
  let p := balancedStableProjection G
  have hnil := localizationGroup_transfinitelyNilpotent G
  have hcountable (T : BalancedSystem (LocalizationGroup G) ℕ) : ∃ x, T.IsSolution x := by
    have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
    let liftCoefficient : LocalizationGroup G → CountableBalancedAdjoined G := fun z => (hp z).choose
    have hcoef : (p : CountableBalancedAdjoined G → LocalizationGroup G) ∘ liftCoefficient = id :=
      funext fun z => (hp z).choose_spec
    let T' := T.mapCoefficients liftCoefficient
    let U := BalancedPresentation.flatten (allCountableSystems G) T'
    obtain ⟨x, hx, _⟩ := BalancedSystem.existsUnique_solution_of_nat (localizationUnit G) hnil
      (allCountableSystems_solution G) U
    have h := BalancedPresentation.solution_of_flatten (allCountableSystems G) T' p hnil hx
    have hT : T'.mapCoefficients p = T := by
      change (T.mapCoefficients liftCoefficient).mapCoefficients p = T
      rw [BalancedSystem.mapCoefficients_comp, hcoef, BalancedSystem.mapCoefficients_id]
    rw [hT] at h
    exact ⟨_, h⟩
  intro J T
  have hnat (S : BalancedSystem (LocalizationGroup G) ℕ) :
      ∃ x, (S.mapCoefficients id).IsSolution x := by
    rw [BalancedSystem.mapCoefficients_id]
    exact hcountable S
  simpa only [BalancedSystem.mapCoefficients_id] using
    BalancedSystem.existsUnique_solution_of_nat id hnil hnat T

/-- The constructed group and unit have the universal HZ-localization property. -/
theorem localizationUnit_isHZLocalization : IsHZLocalization (localizationUnit G) :=
  ⟨localizationUnit_isHZMap G, (localizationGroup_hasUniqueBalancedSolutions G).isHZLocal⟩

/-- The HZ-length of a group, computed from the constructed localization. -/
noncomputable def hzLength : Ordinal.{u} :=
  transfiniteNilpotencyLength (localizationGroup_transfinitelyNilpotent G)

variable {G} {H K : Type u} [Group H] [Group K]

/-- The homomorphism induced between the constructed localizations. -/
noncomputable def localizationMap (f : G →* H) : LocalizationGroup G →* LocalizationGroup H :=
  (localizationUnit_isHZLocalization G).lift (localizationUnit_isHZLocalization H).localTarget
    ((localizationUnit H).comp f)

@[simp] theorem localizationMap_comp_unit (f : G →* H) :
    (localizationMap f).comp (localizationUnit G) = (localizationUnit H).comp f :=
  (localizationUnit_isHZLocalization G).lift_comp (localizationUnit_isHZLocalization H).localTarget _

@[simp] theorem localizationMap_id :
    localizationMap (MonoidHom.id G) = MonoidHom.id (LocalizationGroup G) := by
  apply (localizationUnit_isHZLocalization G).hom_ext (localizationUnit_isHZLocalization G).localTarget
  simp

theorem localizationMap_comp (f : G →* H) (g : H →* K) :
    localizationMap (g.comp f) = (localizationMap g).comp (localizationMap f) := by
  apply (localizationUnit_isHZLocalization G).hom_ext (localizationUnit_isHZLocalization K).localTarget
  rw [MonoidHom.comp_assoc, localizationMap_comp_unit, localizationMap_comp_unit]
  calc
    _ = ((localizationUnit K).comp g).comp f := by rw [MonoidHom.comp_assoc]
    _ = ((localizationMap g).comp (localizationUnit H)).comp f := by rw [localizationMap_comp_unit]
    _ = _ := by rw [MonoidHom.comp_assoc]

end HZFormalization
