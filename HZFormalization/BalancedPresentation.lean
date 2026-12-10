import HZFormalization.BalancedEquations
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Adjoining a solution of a balanced system by a relative presentation -/

universe u v

namespace HZFormalization.BalancedPresentation

variable {G J : Type u} [Group G]

/-- Evaluation of the free presentation with one generator for each element of the group. -/
def baseEval (G : Type u) [Group G] : FreeGroup G →* G := FreeGroup.lift id

@[simp] theorem baseEval_of (g : G) : baseEval G (FreeGroup.of g) = g := by
  simp [baseEval]

theorem baseEval_surjective : Function.Surjective (baseEval G) :=
  fun g => ⟨FreeGroup.of g, baseEval_of g⟩

/-- Inclusion of the original free generators into the enlarged free group. -/
def baseInclusion : FreeGroup G →* FreeGroup (G ⊕ J) := FreeGroup.map Sum.inl

/-- The original generators in the enlarged free group. -/
def oldGenerator (g : G) : FreeGroup (G ⊕ J) := FreeGroup.of (Sum.inl g)

/-- The new variable generators in the enlarged free group. -/
def newGenerator (j : J) : FreeGroup (G ⊕ J) := FreeGroup.of (Sum.inr j)

omit [Group G] in
@[simp] theorem baseInclusion_of (g : G) : baseInclusion (J := J) (FreeGroup.of g) = oldGenerator g := by
  simp [baseInclusion, oldGenerator]

/-- A right-hand side read as a word in the enlarged free group. -/
def freeWord (w : EquationWord G J) : FreeGroup (G ⊕ J) :=
  (w.mapCoefficients oldGenerator).eval newGenerator

omit [Group G] in
theorem map_freeWord {K : Type v} [Group K] (f : FreeGroup (G ⊕ J) →* K)
    (w : EquationWord G J) :
    f (freeWord w) = (w.mapCoefficients (f ∘ oldGenerator)).eval (f ∘ newGenerator) := by
  rw [freeWord, ← EquationWord.eval_mapCoefficients]
  congr 1
  simp only [EquationWord.mapCoefficients, List.map_map]
  congr 1
  funext l
  cases l <;> rfl

variable (S : BalancedSystem G J)

/-- The relator for the equation indexed by `j`. -/
def equationRelator (j : J) : FreeGroup (G ⊕ J) := newGenerator j * (freeWord (S.rhs j))⁻¹

/-- Old relations and one relation for each new equation. -/
def relators : Set (FreeGroup (G ⊕ J)) :=
  baseInclusion '' ((baseEval G).ker : Set (FreeGroup G)) ∪ Set.range (equationRelator S)

/-- The relation subgroup of the enlarged free presentation. -/
def relations : Subgroup (FreeGroup (G ⊕ J)) := Subgroup.normalClosure (relators S)

instance : (relations S).Normal := inferInstanceAs (Subgroup.normalClosure _).Normal

/-- The group obtained by formally adjoining a solution of `S`. -/
abbrev Adjoined := FreeGroup (G ⊕ J) ⧸ relations S

/-- The free presentation map onto the group with the adjoined solution. -/
def presentation : FreeGroup (G ⊕ J) →* Adjoined S := QuotientGroup.mk' _

theorem presentation_surjective : Function.Surjective (presentation S) := QuotientGroup.mk'_surjective _

@[simp] theorem presentation_ker : (presentation S).ker = relations S := QuotientGroup.ker_mk' _

theorem baseRelation_mem (x : (baseEval G).ker) : baseInclusion (J := J) x.val ∈ relations S :=
  Subgroup.subset_normalClosure (Or.inl ⟨x.val, x.property, rfl⟩)

theorem equationRelator_mem (j : J) : equationRelator S j ∈ relations S :=
  Subgroup.subset_normalClosure (Or.inr ⟨j, rfl⟩)

/-- The map from the original group to the relative presentation. -/
def unit : G →* Adjoined S :=
  (QuotientGroup.lift (baseEval G).ker ((presentation S).comp baseInclusion) (by
    intro x hx
    change presentation S (baseInclusion x) = 1
    exact (QuotientGroup.eq_one_iff (N := relations S) _).mpr (baseRelation_mem S ⟨x, hx⟩))).comp
    (QuotientGroup.quotientKerEquivOfRightInverse (baseEval G) FreeGroup.of baseEval_of).symm.toMonoidHom

@[simp] theorem unit_apply (g : G) : unit S g = presentation S (oldGenerator g) := rfl

theorem unit_comp_baseEval : (unit S).comp (baseEval G) = (presentation S).comp baseInclusion := by
  apply FreeGroup.ext_hom
  intro g
  simp

/-- The adjoined solution. -/
def variableValue (j : J) : Adjoined S := presentation S (newGenerator j)

theorem variableValue_isSolution : (S.mapCoefficients (unit S)).IsSolution (variableValue S) := by
  intro j
  have h : presentation S (equationRelator S j) = 1 :=
    (QuotientGroup.eq_one_iff (N := relations S) _).mpr (equationRelator_mem S j)
  rw [equationRelator, map_mul, map_inv, mul_inv_eq_one] at h
  rw [variableValue, h, map_freeWord]
  rfl

variable {K : Type v} [Group K]

/-- Extend a homomorphism by choosing a solution of the transported system. -/
def lift (f : G →* K) (x : J → K) (hx : (S.mapCoefficients f).IsSolution x) : Adjoined S →* K :=
  QuotientGroup.lift (relations S) (FreeGroup.lift (Sum.elim f x)) (by
    let F : FreeGroup (G ⊕ J) →* K := FreeGroup.lift (Sum.elim f x)
    have hold : F.comp baseInclusion = f.comp (baseEval G) := by
      apply FreeGroup.ext_hom
      intro g
      simp [F, oldGenerator]
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨r, hr, rfl⟩ | ⟨j, rfl⟩)
    · have hr' : baseEval G r = 1 := hr
      change (F.comp baseInclusion) r = 1
      rw [hold, MonoidHom.comp_apply, hr', map_one]
    · change F (equationRelator S j) = 1
      rw [equationRelator, map_mul, map_inv, mul_inv_eq_one, map_freeWord]
      have hleft : F ∘ oldGenerator = f := funext fun g => by simp [F, oldGenerator]
      have hright : F ∘ newGenerator = x := funext fun i => by simp [F, newGenerator]
      rw [hleft, hright]
      exact (congrFun hright j).trans (hx j))

@[simp] theorem lift_unit (f : G →* K) (x : J → K) (hx) (g : G) :
    lift S f x hx (unit S g) = f g := by
  rw [unit_apply]
  change FreeGroup.lift (Sum.elim f x) (oldGenerator g) = f g
  simp [oldGenerator]

@[simp] theorem lift_variableValue (f : G →* K) (x : J → K) (hx) (j : J) :
    lift S f x hx (variableValue S j) = x j := by
  change FreeGroup.lift (Sum.elim f x) (newGenerator j) = x j
  simp [newGenerator]

/-- Maps out of the relative presentation are determined on the original group and on variables. -/
theorem hom_ext {a b : Adjoined S →* K} (hG : a.comp (unit S) = b.comp (unit S))
    (hJ : ∀ j, a (variableValue S j) = b (variableValue S j)) : a = b := by
  have h : a.comp (presentation S) = b.comp (presentation S) := by
    apply FreeGroup.ext_hom
    rintro (g | j)
    · exact DFunLike.congr_fun hG g
    · exact hJ j
  apply MonoidHom.ext
  intro y
  obtain ⟨z, rfl⟩ := presentation_surjective S y
  exact DFunLike.congr_fun h z

end HZFormalization.BalancedPresentation
