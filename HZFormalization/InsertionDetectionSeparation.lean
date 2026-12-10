import HZFormalization.InsertionTorsionFree
import HZFormalization.UncountableLinearSeparation
import HZFormalization.OreDetectionInput

/-! # Choosing the coefficient homomorphism for residual detection -/

namespace HZFormalization

open scoped nonZeroDivisors Ordinal
open OreLocalization

noncomputable section

attribute [local instance] OreTowerStage.oreSet insertionSuccessorModule

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 700000

/-- The multiplicative form of the group action on an additive group-algebra module. -/
def groupAlgebraModuleMulAction (B M : Type*) [Group B] [AddCommGroup M]
    [Module (MonoidAlgebra ℚ B) M] : B →* MulAut (Multiplicative M) where
  toFun b := (groupAlgebraModuleAction B M b).toMultiplicative
  map_one' := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd
    (DFunLike.congr_fun (map_one (groupAlgebraModuleAction B M)) x.toAdd)
  map_mul' b c := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd
    (DFunLike.congr_fun (map_mul (groupAlgebraModuleAction B M) b c) x.toAdd)

variable (C : OreTowerStage.{0})

local notation "B" => C.successor.carrier
local notation "S" => MonoidAlgebra ℚ B
local notation "D" => C.successor.Fraction
local notation "U" => InsertionModule C ℚ

/-- The insertion semidirect product appearing in the induction step. -/
abbrev InsertionDetectionGroup := Multiplicative U ⋊[groupAlgebraModuleMulAction B U] B

/-- A coefficient form with prescribed values on the first lamp and one vector of the
uncountable family. Its restriction to the insertion module intertwines the group action. -/
theorem exists_insertion_detection_form (m : U) (hm : m ≠ 0) (W : Set U)
    (hW : ¬ W.Countable) (a : D) :
    ∃ w ∈ W, ∃ l : U →+ D, l m = 1 ∧ l w = a ∧
      ∀ b : B, ∀ x : U,
        l (MonoidAlgebra.of ℚ B b • x) = (C.successor.fractionUnits b : D) * l x := by
  let J := OreLocalization S⁰ U
  let j : U →+ J :=
    { toFun := fun x => x /ₒ (1 : S⁰)
      map_zero' := (zero_oreDiv _).trans rfl
      map_add' := fun _ _ => add_oreDiv.symm }
  have hj : Function.Injective j := insertionOreLocalizationUnit_injective C ℚ
  letI : Countable D := C.successor.fraction_countable
  let P := Submodule.span D ({j m} : Set J)
  have hP : (P : Set J).Countable := countable_submodule_span _ (Set.countable_singleton _)
  have hW' : ¬ (j '' W).Countable := fun h =>
    hW (Set.countable_of_injective_of_countable_image hj.injOn h)
  obtain ⟨w', ⟨w, hw, rfl⟩, hwm⟩ := Set.not_subset.mp
    (show ¬ j '' W ⊆ (P : Set J) from fun h => hW' (hP.mono h))
  have hm' : j m ∉ (⊥ : Submodule D J) := by
    simpa only [Submodule.mem_bot, ← map_zero j, hj.eq_iff] using hm
  obtain ⟨f, _, hfm⟩ := (0 : (⊥ : Submodule D J) →ₗ[D] D).exists_extend_of_notMem hm' 1
  obtain ⟨L, hL, hLw⟩ := (f.comp P.subtype).exists_extend_of_notMem hwm a
  refine ⟨w, hw, L.toAddMonoidHom.comp j, ?_, hLw, ?_⟩
  · exact (DFunLike.congr_fun hL ⟨j m, Submodule.mem_span_singleton_self _⟩).trans hfm
  · intro b x
    change L ((MonoidAlgebra.of ℚ B b • x) /ₒ (1 : S⁰)) =
      (C.successor.fractionUnits b : D) * L (j x)
    have hjb : (C.successor.fractionUnits b : D) • j x =
        (MonoidAlgebra.of ℚ B b • x) /ₒ (1 : S⁰) := by
      change (MonoidAlgebra.of ℚ B b /ₒ (1 : S⁰)) • (x /ₒ (1 : S⁰)) = _
      rw [oreDiv_one_smul, smul_oreDiv_one]
    rw [← hjb, map_smul]
    rfl

/-- The resulting form induces the morphism under the distinguished base group. -/
def insertionDetectionCoefficientMap (l : U →+ D)
    (hl : ∀ b : B, ∀ x : U,
      l (MonoidAlgebra.of ℚ B b • x) = (C.successor.fractionUnits b : D) * l x) :
    InsertionDetectionGroup C →* C.successor.successor.carrier :=
  SemidirectProduct.map l.toMultiplicative (MonoidHom.id _) (by
    intro b
    apply MonoidHom.ext
    intro x
    exact congrArg Multiplicative.ofAdd (hl b x.toAdd))

/-- An uncountable family of lamp values realizing the surface relation yields the
input to Proposition 6.20. The form chosen in the Ore localization fixes the right
coordinate and preserves the prescribed map and its depth. -/
theorem nonempty_oreDetectionInput_of_insertionSurfaceFamily {A G E K : Type}
    [Group A] [Group G] [Group E] [Group K] (aToC : A →* B) (η : G →* E) (ζ : G →* A)
    (f : K →* E) (k : ℕ) (g : B) (ρ : E →* InsertionDetectionGroup C)
    (hζ : IsZetaMap η ζ (SemidirectProduct.inr.comp aToC) ρ)
    (hdepth : HasLowerCentralDepth ρ ((ω : Ordinal.{0}) ^ (↑(k + 1) : Ordinal.{0})))
    (c d : iteratedResidual K k) (m n : U) (hm : m ≠ 0)
    (hc : ρ (f c) = ⟨Multiplicative.ofAdd m, 1⟩) (hd : ρ (f d) = ⟨Multiplicative.ofAdd n, g⟩)
    (W : Set U) (hW : ¬ W.Countable)
    (hsurface : ∀ w ∈ W, ∃ r s : K, ρ (f r) = ⟨Multiplicative.ofAdd w, 1⟩ ∧ ρ (f s) = 1 ∧
      inverseFirstCommutator r c * inverseFirstCommutator s d ∈ iteratedResidual K (k + 1)) :
    Nonempty (OreDetectionInputAlong C.successor aToC η ζ f k g) := by
  obtain ⟨w, hw, l, hlm, hlw, hl⟩ := exists_insertion_detection_form C m hm W hW
    (C.successor.fractionUnits g : D)
  obtain ⟨r, s, hr, hs, hrel⟩ := hsurface w hw
  let p := insertionDetectionCoefficientMap C l hl
  have hp : p.comp (SemidirectProduct.inr.comp aToC) = C.successor.successorInclusion.comp aToC := by
    apply MonoidHom.ext
    intro a
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd (map_zero l)
    · rfl
  refine ⟨⟨p.comp ρ, hζ.postcomp p hp, hdepth.postcomp p, c, r, s, d, d.property,
    ?_, ?_, ?_, ?_, hrel⟩⟩
  · change p (ρ (f c)) = _
    rw [hc]
    exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd hlm) rfl
  · change p (ρ (f r)) = _
    rw [hr]
    exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd hlw) rfl
  · change p (ρ (f s)) = _
    rw [hs, map_one]
  · change (p (ρ (f d))).right = _
    rw [hd]
    rfl

end
end HZFormalization
