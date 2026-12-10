import HZFormalization.LowerCentral

/-! # Pronilpotent completion as a compatible family of lower central quotients -/

universe u v w z

namespace HZFormalization

open scoped commutatorElement

variable (G : Type u) [Group G]

/-- The quotient of a group by a stage of its transfinite lower central series. -/
abbrev LowerCentralQuotient (α : Ordinal.{v}) := G ⧸ lowerCentral G α

/-- The transition from a later stage to an earlier stage. -/
noncomputable def quotientTransition {α β : Ordinal.{v}} (h : α ≤ β) :
    LowerCentralQuotient G β →* LowerCentralQuotient G α :=
  QuotientGroup.map _ _ (MonoidHom.id G) (lowerCentral_antitone G h)

@[simp] theorem quotientTransition_mk {α β : Ordinal.{v}} (h : α ≤ β) (g : G) :
    quotientTransition G h (QuotientGroup.mk' (lowerCentral G β) g) =
      QuotientGroup.mk' (lowerCentral G α) g := rfl

theorem quotientTransition_surjective {α β : Ordinal.{v}} (h : α ≤ β) :
    Function.Surjective (quotientTransition G h) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G α) x
  exact ⟨QuotientGroup.mk' (lowerCentral G β) g, rfl⟩

theorem quotientTransition_ker {α β : Ordinal.{v}} (h : α ≤ β) :
    (quotientTransition G h).ker = (lowerCentral G α).map (QuotientGroup.mk' (lowerCentral G β)) := by
  rw [quotientTransition, QuotientGroup.ker_map, Subgroup.comap_id]

/-- The successive-stage quotient is a central extension, as in Lemma 2.1. -/
theorem quotientTransition_succ_ker_le_center (α : Ordinal.{v}) (hα : α ≠ 0) :
    (quotientTransition G (Order.le_succ α)).ker ≤
      Subgroup.center (LowerCentralQuotient G (Order.succ α)) := by
  intro x hx
  rw [quotientTransition_ker] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G (Order.succ α)) y
  have h : QuotientGroup.mk' (lowerCentral G (Order.succ α)) ⁅a, b⁆ = 1 := by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', lowerCentral_succ G α hα]
    exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b)
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
  exact h.symm

theorem quotientTransition_injective_iff {α β : Ordinal.{v}} (h : α ≤ β) :
    Function.Injective (quotientTransition G h) ↔ lowerCentral G α = lowerCentral G β := by
  rw [← MonoidHom.ker_eq_bot_iff, quotientTransition, QuotientGroup.ker_map, Subgroup.comap_id,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact ⟨fun hle => le_antisymm hle (lowerCentral_antitone G h), fun heq => heq.le⟩

variable {G} {H : Type w} [Group H]

/-- The homomorphism on lower central quotients induced by a group homomorphism. -/
noncomputable def quotientMap (f : G →* H) (α : Ordinal.{v}) :
    LowerCentralQuotient G α →* LowerCentralQuotient H α :=
  QuotientGroup.map _ _ f (Subgroup.map_le_iff_le_comap.mp (lowerCentral_map_le f α))

@[simp] theorem quotientMap_mk (f : G →* H) (α : Ordinal.{v}) (g : G) :
    quotientMap f α (QuotientGroup.mk' (lowerCentral G α) g) =
      QuotientGroup.mk' (lowerCentral H α) (f g) := rfl

theorem quotientMap_transition (f : G →* H) {α β : Ordinal.{v}} (h : α ≤ β)
    (x : LowerCentralQuotient G β) :
    quotientTransition H h (quotientMap f β x) = quotientMap f α (quotientTransition G h x) :=
  QuotientGroup.induction_on x fun _ => rfl

@[simp] theorem quotientMap_id (α : Ordinal.{v}) (x : LowerCentralQuotient G α) :
    quotientMap (MonoidHom.id G) α x = x :=
  QuotientGroup.induction_on x fun _ => rfl

theorem quotientMap_comp {K : Type z} [Group K] (f : G →* H) (g : H →* K)
    (α : Ordinal.{v}) (x : LowerCentralQuotient G α) :
    quotientMap (g.comp f) α x = quotientMap g α (quotientMap f α x) :=
  QuotientGroup.induction_on x fun _ => rfl

/-- A single homomorphism realizes the isomorphisms on all finite lower central quotients. -/
def IsLowerCentralEquivalence (f : G →* H) : Prop :=
  ∀ n : ℕ, Function.Bijective (quotientMap f (↑(n + 1) : Ordinal.{0}))

variable (G)

/-- The finite lower central quotients indexed from zero, where index `n` means stage `n + 1`. -/
abbrev FiniteCentralQuotient (n : ℕ) := LowerCentralQuotient G (↑(n + 1) : Ordinal.{0})

/-- The transition map of the finite lower central tower. -/
noncomputable def finiteTransition {i j : ℕ} (h : i ≤ j) :
    FiniteCentralQuotient G j →* FiniteCentralQuotient G i :=
  quotientTransition G (by exact_mod_cast Nat.succ_le_succ h)

@[simp] theorem finiteTransition_mk {i j : ℕ} (h : i ≤ j) (g : G) :
    finiteTransition G h (QuotientGroup.mk' (lowerCentral G (↑(j + 1) : Ordinal.{0})) g) =
      QuotientGroup.mk' (lowerCentral G (↑(i + 1) : Ordinal.{0})) g := rfl

/-- A lower central equivalence preserves equality of any two comparable finite stages. -/
theorem finite_stages_eq_iff {f : G →* H} (hf : IsLowerCentralEquivalence f)
    {i j : ℕ} (h : i ≤ j) :
    lowerCentral G (↑(i + 1) : Ordinal.{0}) = lowerCentral G (↑(j + 1) : Ordinal.{0}) ↔
    lowerCentral H (↑(i + 1) : Ordinal.{0}) = lowerCentral H (↑(j + 1) : Ordinal.{0}) := by
  let h' : (↑(i + 1) : Ordinal.{0}) ≤ (↑(j + 1) : Ordinal.{0}) :=
    by exact_mod_cast Nat.succ_le_succ h
  rw [← quotientTransition_injective_iff G h', ← quotientTransition_injective_iff H h']
  constructor
  · intro hg y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := (hf j).2 y₁
    obtain ⟨x₂, rfl⟩ := (hf j).2 y₂
    rw [quotientMap_transition, quotientMap_transition] at hy
    exact congrArg (quotientMap f _) (hg ((hf i).1 hy))
  · intro hh x₁ x₂ hx
    apply (hf j).1 (hh _)
    rw [quotientMap_transition, quotientMap_transition, hx]

/-- The compatible tuples form a subgroup of the product of finite-stage quotients. -/
noncomputable def completionSubgroup : Subgroup (∀ n, FiniteCentralQuotient G n) where
  carrier := {x | ∀ i j (h : i ≤ j), finiteTransition G h (x j) = x i}
  one_mem' := fun _ _ _ => map_one _
  mul_mem' := by
    intro x y hx hy i j h
    change finiteTransition G h (x j * y j) = x i * y i
    rw [map_mul, hx i j h, hy i j h]
  inv_mem' := by
    intro x hx i j h
    change finiteTransition G h (x j)⁻¹ = (x i)⁻¹
    rw [map_inv, hx i j h]

/-- The integral pronilpotent completion, with its underlying abstract group structure. -/
noncomputable abbrev Completion := completionSubgroup G

/-- Projection to a finite lower central quotient. -/
noncomputable def completionProjection (n : ℕ) : Completion G →* FiniteCentralQuotient G n where
  toFun x := x.val n
  map_one' := rfl
  map_mul' _ _ := rfl

theorem completion_compatible (x : Completion G) {i j : ℕ} (h : i ≤ j) :
    finiteTransition G h (completionProjection G j x) = completionProjection G i x :=
  x.property i j h

@[ext] theorem completion_ext {x y : Completion G}
    (h : ∀ n, completionProjection G n x = completionProjection G n y) : x = y :=
  Subtype.ext (funext h)

/-- A compatible family of homomorphisms into the finite quotients induces a map to the limit. -/
noncomputable def completionLift {K : Type w} [Group K]
    (f : ∀ n, K →* FiniteCentralQuotient G n)
    (hf : ∀ i j (h : i ≤ j) x, finiteTransition G h (f j x) = f i x) : K →* Completion G where
  toFun x := ⟨fun n => f n x, fun i j h => hf i j h x⟩
  map_one' := completion_ext G fun n => map_one (f n)
  map_mul' x y := completion_ext G fun n => map_mul (f n) x y

@[simp] theorem completionProjection_lift {K : Type w} [Group K]
    (f : ∀ n, K →* FiniteCentralQuotient G n) (hf) (x : K) (n : ℕ) :
    completionProjection G n (completionLift G f hf x) = f n x := rfl

/-- The canonical homomorphism to the pronilpotent completion. -/
noncomputable def completionUnit : G →* Completion G :=
  completionLift G (fun n => QuotientGroup.mk' (lowerCentral G (↑(n + 1) : Ordinal.{0})))
    fun _ _ _ _ => rfl

@[simp] theorem completionProjection_unit (x : G) (n : ℕ) :
    completionProjection G n (completionUnit G x) =
      QuotientGroup.mk' (lowerCentral G (↑(n + 1) : Ordinal.{0})) x := rfl

theorem completionProjection_surjective (n : ℕ) : Function.Surjective (completionProjection G n) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G (↑(n + 1) : Ordinal.{0})) x
  exact ⟨completionUnit G g, rfl⟩

/-- The compatible-tuple completion is residually nilpotent, without a finiteness assumption. -/
theorem lowerCentral_completion_omega0_eq_bot : lowerCentral (Completion G) Ordinal.omega0.{0} = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x = 1
  apply completion_ext G
  intro n
  have hle := lowerCentral_antitone (Completion G) (Ordinal.natCast_lt_omega0 (n + 1)).le
  have hq := lowerCentral_mem_map (completionProjection G n) (hle hx)
  simpa only [lowerCentral_quotient_stage_eq_bot, Subgroup.mem_bot, map_one] using hq

/-- The kernel of the completion unit is exactly the first infinite lower central term. -/
theorem completionUnit_ker : (completionUnit G).ker = lowerCentral G Ordinal.omega0.{0} := by
  rw [lowerCentral_omega0]
  ext x
  rw [Subgroup.mem_iInf]
  constructor
  · intro hx n
    have h := congrArg (completionProjection G n) (MonoidHom.mem_ker.mp hx)
    simpa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] using h
  · intro hx
    apply MonoidHom.mem_ker.mpr
    apply completion_ext G
    intro n
    rw [completionProjection_unit, map_one, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hx n

theorem completionUnit_injective_iff :
    Function.Injective (completionUnit G) ↔ lowerCentral G Ordinal.omega0.{0} = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, completionUnit_ker]

variable {G}

/-- The map on completions, defined componentwise. -/
noncomputable def completionMap (f : G →* H) : Completion G →* Completion H :=
  completionLift H (fun n => (quotientMap f _).comp (completionProjection G n)) (by
    intro i j h x
    change quotientTransition H _ (quotientMap f _ (completionProjection G j x)) =
      quotientMap f _ (completionProjection G i x)
    rw [quotientMap_transition, ← show finiteTransition G h = quotientTransition G _ from rfl,
      completion_compatible])

@[simp] theorem completionProjection_map (f : G →* H) (x : Completion G) (n : ℕ) :
    completionProjection H n (completionMap f x) =
      quotientMap f _ (completionProjection G n x) := rfl

@[simp] theorem completionMap_unit (f : G →* H) (x : G) :
    completionMap f (completionUnit G x) = completionUnit H (f x) := by
  apply completion_ext H
  intro n
  rfl

@[simp] theorem completionMap_id : completionMap (MonoidHom.id G) = MonoidHom.id _ := by
  ext x n
  exact quotientMap_id _ _

theorem completionMap_comp {K : Type z} [Group K] (f : G →* H) (g : H →* K) :
    completionMap (g.comp f) = (completionMap g).comp (completionMap f) := by
  ext x n
  exact quotientMap_comp f g _ _

/-- Isomorphisms on all finite lower central quotients induce an isomorphism of completions. -/
noncomputable def completionEquiv (f : G →* H) (hf : IsLowerCentralEquivalence f) :
    Completion G ≃* Completion H := by
  apply MulEquiv.ofBijective (completionMap f)
  constructor
  · intro x y h
    apply completion_ext G
    intro n
    exact (hf n).1 (congrArg (completionProjection H n) h)
  · intro y
    choose x hx using fun n => (hf n).2 (completionProjection H n y)
    have hcompat : ∀ i j (h : i ≤ j), finiteTransition G h (x j) = x i := by
      intro i j h
      apply (hf i).1
      rw [hx i, ← completion_compatible H y h, ← hx j]
      exact (quotientMap_transition f (by exact_mod_cast Nat.succ_le_succ h) (x j)).symm
    refine ⟨⟨x, hcompat⟩, completion_ext H fun n => hx n⟩

end HZFormalization
