import HZFormalization.NilpotentTruncation

/-! # Abelian semidirect products with a lowering action filtration -/

universe u

namespace HZFormalization

open scoped commutatorElement

variable {M A : Type u} [CommGroup M] [CommGroup A]

/-- If the difference of each action sends the nth lamp subgroup into the next, the positive
finite lower central terms of the semidirect product lie in the corresponding lamp subgroups. -/
theorem lowerCentralSeries_semidirect_le_filtered (action : A →* MulAut M)
    (N : ℕ → Subgroup M) (hzero : N 0 = ⊤)
    (hstep : ∀ n (a : A) (m : M), m ∈ N n → action a m * m⁻¹ ∈ N (n + 1)) (n : ℕ) :
    lowerCentralSeries (M ⋊[action] A) (n + 1) ≤ (N (n + 1)).map SemidirectProduct.inl := by
  induction n with
  | zero =>
    let q : M ⋊[action] A →* (M ⧸ N 1) × A :=
      { toFun := fun g => ((QuotientGroup.mk' (N 1)) g.left, g.right)
        map_one' := by simp
        map_mul' := by
          intro g h
          have htriv : (QuotientGroup.mk' (N 1)) (action g.right h.left) =
              (QuotientGroup.mk' (N 1)) h.left := by
            apply mul_inv_eq_one.mp
            rw [← map_inv, ← map_mul]
            exact (QuotientGroup.eq_one_iff _).mpr (hstep 0 g.right h.left (hzero.symm ▸ Subgroup.mem_top _))
          ext <;> simp
          exact htriv }
    intro g hg
    have hq : q g = 1 := Abelianization.commutator_subset_ker q hg
    have hleft : (QuotientGroup.mk' (N 1)) g.left = 1 := congrArg Prod.fst hq
    have hright : g.right = 1 := congrArg Prod.snd hq
    exact ⟨g.left, (QuotientGroup.eq_one_iff _).mp hleft,
      SemidirectProduct.ext rfl hright.symm⟩
  | succ n ih =>
    change ⁅lowerCentralSeries (M ⋊[action] A) (n + 1), (⊤ : Subgroup (M ⋊[action] A))⁆ ≤ _
    rw [Subgroup.commutator_comm]
    apply Subgroup.commutator_le.mpr
    intro g _ m hm
    obtain ⟨x, hx, rfl⟩ := ih hm
    rw [commutatorElement_def, semidirect_conj_inl, ← map_inv, ← map_mul]
    exact ⟨_, hstep (n + 1) g.right x hx, rfl⟩

/-- A separated lowering filtration makes the semidirect product residually nilpotent. -/
theorem isResiduallyNilpotent_semidirect_of_filtered (action : A →* MulAut M)
    (N : ℕ → Subgroup M) (hzero : N 0 = ⊤)
    (hstep : ∀ n (a : A) (m : M), m ∈ N n → action a m * m⁻¹ ∈ N (n + 1))
    (hsep : ∀ m : M, (∀ n, m ∈ N n) → m = 1) : IsResiduallyNilpotent (M ⋊[action] A) := by
  apply (isResiduallyNilpotent_iff _).mpr
  apply le_bot_iff.mp
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  obtain ⟨m, _, rfl⟩ := lowerCentralSeries_semidirect_le_filtered action N hzero hstep 0 (hg 1)
  apply Subgroup.mem_bot.mpr
  have hm : m = 1 := by
    apply hsep
    intro n
    cases n with
    | zero => rw [hzero]; exact Subgroup.mem_top _
    | succ n =>
      obtain ⟨a, ha, heq⟩ := lowerCentralSeries_semidirect_le_filtered action N hzero hstep n (hg (n + 1))
      rwa [SemidirectProduct.inl_injective heq] at ha
  rw [hm, map_one]

/-- The comparison used in Lemma 6.22 holds as soon as the insertion-module action lowers
its separated filtration. The actual insertion module is a separate input. -/
theorem completion_hom_ext_of_filtered_semidirect {G : Type u} [Group G]
    (action : A →* MulAut M) (N : ℕ → Subgroup M) (hzero : N 0 = ⊤)
    (hstep : ∀ n (a : A) (m : M), m ∈ N n → action a m * m⁻¹ ∈ N (n + 1))
    (hsep : ∀ m : M, (∀ n, m ∈ N n) → m = 1)
    (hab : Function.Surjective (Abelianization.map (completionUnit G)))
    {f g : Completion G →* M ⋊[action] A} (h : f.comp (completionUnit G) = g.comp (completionUnit G)) :
    f = g := hom_ext_of_abelianization_surjective_residuallyNilpotent (completionUnit G) hab
      (isResiduallyNilpotent_semidirect_of_filtered action N hzero hstep hsep) h

end HZFormalization
