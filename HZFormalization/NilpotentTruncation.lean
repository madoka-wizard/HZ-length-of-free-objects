import HZFormalization.LocalCompletion
import HZFormalization.SurfaceRelation

/-! # Abstract homomorphisms into inverse limits of nilpotent truncations -/

universe u

namespace HZFormalization

variable {G H K : Type u} [Group G] [Group H] [Group K]

private theorem finiteTransition_ker_center (K : Type u) [Group K] (n : ℕ) :
    (finiteTransition K (Nat.le_succ n)).ker ≤ Subgroup.center (FiniteCentralQuotient K (n + 1)) := by
  intro a ha
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  exact completionProjection_unit_mem_center n
    ((completionProjection_unit_eq_one_iff n x).mp (MonoidHom.mem_ker.mp ha))

/-- An abelianization-surjective map detects equality of maps into a residually nilpotent
group. No continuity of the maps is assumed. -/
theorem hom_ext_of_abelianization_surjective_residuallyNilpotent (f : G →* H)
    (hf : Function.Surjective (Abelianization.map f)) (hK : IsResiduallyNilpotent K)
    {g h : H →* K} (heq : g.comp f = h.comp f) : g = h := by
  let q (n : ℕ) := (completionProjection K n).comp (completionUnit K)
  have hstage (n : ℕ) : (q n).comp g = (q n).comp h := by
    induction n with
    | zero =>
      apply MonoidHom.ext
      intro x
      have hg : q 0 (g x) = 1 := (completionProjection_unit_eq_one_iff 0 _).mpr (by simp)
      have hh : q 0 (h x) = 1 := (completionProjection_unit_eq_one_iff 0 _).mpr (by simp)
      exact hg.trans hh.symm
    | succ n ih =>
      apply eq_of_abelianization_surjective_of_central_ker (finiteTransition K (Nat.le_succ n))
        (finiteTransition_ker_center K n) f hf
      · exact MonoidHom.ext fun x => DFunLike.congr_fun ih x
      · exact MonoidHom.ext fun x => congrArg (q (n + 1)) (DFunLike.congr_fun heq x)
  apply MonoidHom.ext
  intro x
  apply (completionUnit_injective_iff K).mpr hK
  apply completion_ext K
  intro n
  exact DFunLike.congr_fun (hstage n) x

/-- A separated family of projections to nilpotent groups detects residual nilpotence. -/
theorem isResiduallyNilpotent_of_separating_truncations {T : ℕ → Type u} [∀ n, Group (T n)]
    (p : ∀ n, H →* T n) (hsep : ∀ a b : H, (∀ n, p n a = p n b) → a = b)
    (hnil : ∀ n, lowerCentralSeries (T n) (n + 1) = ⊥) : IsResiduallyNilpotent H := by
  apply (isResiduallyNilpotent_iff H).mpr
  apply le_bot_iff.mp
  intro a ha
  rw [Subgroup.mem_iInf] at ha
  apply Subgroup.mem_bot.mpr
  apply hsep
  intro n
  have hm := lowerCentralSeries.map (p n) (n + 1) (Subgroup.mem_map_of_mem (p n) (ha (n + 1)))
  rw [hnil n, Subgroup.mem_bot] at hm
  exact hm.trans (map_one (p n)).symm

/-- A homomorphism to a complete separated tower of nilpotent truncations extends to the
compatible-tuple completion. Existence needs no finite generation or localization hypothesis. -/
theorem exists_completion_extension_of_truncations {T : ℕ → Type u} [∀ n, Group (T n)]
    (p : ∀ n, H →* T n) (t : ∀ i j : ℕ, i ≤ j → T j →* T i)
    (ht : ∀ i j (hij : i ≤ j), (t i j hij).comp (p j) = p i)
    (hsep : ∀ a b : H, (∀ n, p n a = p n b) → a = b)
    (hcomplete : ∀ x : (n : ℕ) → T n, (∀ i j (hij : i ≤ j), t i j hij (x j) = x i) →
      ∃ a : H, ∀ n, p n a = x n)
    (hnil : ∀ n, lowerCentralSeries (T n) (n + 1) = ⊥) (f : G →* H) :
    ∃ l : Completion G →* H, l.comp (completionUnit G) = f := by
  let liftStage (n : ℕ) : FiniteCentralQuotient G (n + 1) →* T n :=
    QuotientGroup.lift _ ((p n).comp f) (by
      rw [lowerCentral_natCast_succ]
      apply (Subgroup.map_eq_bot_iff _).mp
      apply le_bot_iff.mp
      exact (lowerCentralSeries.map ((p n).comp f) (n + 1)).trans (hnil n).le)
  let component (n : ℕ) := (liftStage n).comp (completionProjection G (n + 1))
  have hcompat (z : Completion G) (i j : ℕ) (hij : i ≤ j) :
      t i j hij (component j z) = component i z := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ (completionProjection G (j + 1) z)
    have hai : QuotientGroup.mk' (lowerCentral G (↑(i + 1 + 1) : Ordinal.{0})) a =
        completionProjection G (i + 1) z := by
      rw [← completion_compatible G z (Nat.succ_le_succ hij), ← ha]
      rfl
    change t i j hij (liftStage j (completionProjection G (j + 1) z)) =
      liftStage i (completionProjection G (i + 1) z)
    rw [← ha, ← hai]
    exact DFunLike.congr_fun (ht i j hij) (f a)
  choose value hvalue using fun z : Completion G => hcomplete (fun n => component n z) (hcompat z)
  let l : Completion G →* H :=
    { toFun := value
      map_one' := by
        apply hsep
        intro n
        rw [hvalue, map_one, map_one]
      map_mul' := by
        intro a b
        apply hsep
        intro n
        rw [hvalue, map_mul, map_mul, hvalue, hvalue] }
  refine ⟨l, ?_⟩
  apply MonoidHom.ext
  intro a
  apply hsep
  intro n
  change p n (value (completionUnit G a)) = p n (f a)
  rw [hvalue]
  rfl

/-- With abelianization surjectivity of the completion unit, the extension is unique.
This is the abstract-homomorphism assertion of Lemma 6.4(1) for a nilpotent tower. -/
theorem existsUnique_completion_extension_of_truncations {T : ℕ → Type u} [∀ n, Group (T n)]
    (p : ∀ n, H →* T n) (t : ∀ i j : ℕ, i ≤ j → T j →* T i)
    (ht : ∀ i j (hij : i ≤ j), (t i j hij).comp (p j) = p i)
    (hsep : ∀ a b : H, (∀ n, p n a = p n b) → a = b)
    (hcomplete : ∀ x : (n : ℕ) → T n, (∀ i j (hij : i ≤ j), t i j hij (x j) = x i) →
      ∃ a : H, ∀ n, p n a = x n)
    (hnil : ∀ n, lowerCentralSeries (T n) (n + 1) = ⊥)
    (hab : Function.Surjective (Abelianization.map (completionUnit G))) (f : G →* H) :
    ∃! l : Completion G →* H, l.comp (completionUnit G) = f := by
  obtain ⟨l, hl⟩ := exists_completion_extension_of_truncations p t ht hsep hcomplete hnil f
  refine ⟨l, hl, fun l' hl' => ?_⟩
  exact hom_ext_of_abelianization_surjective_residuallyNilpotent (completionUnit G) hab
    (isResiduallyNilpotent_of_separating_truncations p hsep hnil) (hl'.trans hl.symm)

/-- Maps to another pronilpotent completion extend from the original group. -/
theorem exists_completion_extension_to_completion (f : G →* Completion H) :
    ∃ l : Completion G →* Completion H, l.comp (completionUnit G) = f := by
  apply exists_completion_extension_of_truncations (completionProjection H)
    (fun i j h => finiteTransition H h)
  · exact fun _ _ hij => MonoidHom.ext fun x => completion_compatible H x hij
  · exact fun _ _ h => completion_ext H h
  · intro x hx
    exact ⟨⟨x, hx⟩, fun _ => rfl⟩
  · intro n
    have hn : lowerCentralSeries (FiniteCentralQuotient H n) n = ⊥ := by
      rw [← lowerCentral_natCast_succ.{u, 0} (FiniteCentralQuotient H n) n,
        lowerCentral_quotient_stage_eq_bot]
    exact le_bot_iff.mp ((lowerCentralSeries_antitone (Nat.le_succ n)).trans hn.le)

end HZFormalization
