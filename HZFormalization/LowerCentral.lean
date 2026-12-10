import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# The paper-indexed transfinite lower central series

The manuscript starts its lower central series at one. We also give stage zero
the value `⊤`, so the zero successor is exceptional. Every positive successor
is a commutator and every nonzero limit is an intersection.
-/

universe u v w

namespace HZFormalization

open scoped commutatorElement

variable (G : Type u) [Group G]

/-- The one-based transfinite lower central series, with an auxiliary stage zero. -/
noncomputable def lowerCentral (α : Ordinal.{v}) : Subgroup G :=
  Ordinal.limitRecOn α ⊤
    (fun β N => if β = 0 then ⊤ else ⁅N, ⊤⁆)
    (fun β _ N => ⨅ γ, ⨅ h : γ < β, N γ h)

@[simp] theorem lowerCentral_zero : lowerCentral G (0 : Ordinal.{v}) = ⊤ := by
  simp [lowerCentral]

theorem lowerCentral_succ (α : Ordinal.{v}) (hα : α ≠ 0) :
    lowerCentral G (Order.succ α) = ⁅lowerCentral G α, ⊤⁆ := by
  simp only [lowerCentral, Ordinal.limitRecOn_succ, if_neg hα]

@[simp] theorem lowerCentral_one : lowerCentral G (1 : Ordinal.{v}) = ⊤ := by
  simpa [lowerCentral] using
    (Ordinal.limitRecOn_succ (motive := fun _ => Subgroup G) 0 ⊤
      (fun β N => if β = 0 then ⊤ else ⁅N, ⊤⁆)
      (fun β _ N => ⨅ γ, ⨅ h : γ < β, N γ h))

theorem lowerCentral_limit (α : Ordinal.{v}) (hα : Order.IsSuccLimit α) :
    lowerCentral G α = ⨅ β, ⨅ _ : β < α, lowerCentral G β := by
  exact Ordinal.limitRecOn_limit _ _ _ _ hα

instance lowerCentral_normal (α : Ordinal.{v}) : (lowerCentral G α).Normal := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [lowerCentral_zero]; infer_instance
  | succ α ih =>
    by_cases hα : α = 0
    · subst α
      rw [lowerCentral, Ordinal.limitRecOn_succ, if_pos rfl]
      infer_instance
    · rw [lowerCentral_succ G α hα]
      infer_instance
  | limit α hα ih =>
    rw [lowerCentral_limit G α hα]
    exact ⟨fun x hx g => by
      simp only [Subgroup.mem_iInf] at hx ⊢
      intro β hβ
      exact (ih β hβ).conj_mem x (hx β hβ) g⟩

theorem lowerCentral_succ_le (α : Ordinal.{v}) :
    lowerCentral G (Order.succ α) ≤ lowerCentral G α := by
  by_cases hα : α = 0
  · subst α
    simp
  · rw [lowerCentral_succ G α hα]
    exact Subgroup.commutator_le_left _ _

theorem lowerCentral_antitone : Antitone (lowerCentral G : Ordinal.{v} → Subgroup G) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero =>
    have hα : α = 0 := le_bot_iff.mp hαβ
    subst α
    exact le_rfl
  | succ β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · exact (lowerCentral_succ_le G β).trans (ih (Order.le_of_lt_succ hlt))
  | limit β hβ ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · rw [lowerCentral_limit G β hβ]
      exact iInf_le_of_le α (iInf_le_of_le hlt le_rfl)

/-- The first infinite stage is the intersection of the finite positive stages. -/
theorem lowerCentral_omega0 :
    lowerCentral G Ordinal.omega0.{v} = ⨅ n : ℕ, lowerCentral G (↑(n + 1) : Ordinal.{v}) := by
  rw [lowerCentral_limit G _ Ordinal.isSuccLimit_omega0]
  apply le_antisymm
  · refine le_iInf fun n => ?_
    exact iInf_le_of_le _ (iInf_le _ (Ordinal.natCast_lt_omega0 (n + 1)))
  · refine le_iInf fun β => le_iInf fun hβ => ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
    exact iInf_le_of_le n (lowerCentral_antitone G (by simp))

variable {G} {H : Type w} [Group H]

/-- Homomorphisms preserve all transfinite stages, including limit stages. -/
theorem lowerCentral_map_le (f : G →* H) (α : Ordinal.{v}) :
    (lowerCentral G α).map f ≤ lowerCentral H α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | succ α ih =>
    by_cases hα : α = 0
    · subst α
      simp
    · rw [lowerCentral_succ G α hα, lowerCentral_succ H α hα,
        Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih le_top
  | limit α hα ih =>
    rw [lowerCentral_limit H α hα]
    refine le_iInf fun β => le_iInf fun hβ => ?_
    exact (Subgroup.map_mono (lowerCentral_antitone G (le_of_lt hβ))).trans (ih β hβ)

/-- A surjection maps each finite lower central term onto its counterpart. -/
theorem lowerCentral_map_natCast (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    (lowerCentral G (n : Ordinal.{v})).map f = lowerCentral H (n : Ordinal.{v}) := by
  induction n with
  | zero => simp [Subgroup.map_top_of_surjective f hf]
  | succ n ih =>
    cases n with
    | zero => simpa using Subgroup.map_top_of_surjective f hf
    | succ n =>
      rw [Ordinal.natCast_succ, lowerCentral_succ G _ (by simp),
        lowerCentral_succ H _ (by simp), Subgroup.map_commutator, ih,
        Subgroup.map_top_of_surjective f hf]

theorem lowerCentral_mem_map (f : G →* H) {α : Ordinal.{v}} {g : G}
    (hg : g ∈ lowerCentral G α) : f g ∈ lowerCentral H α :=
  lowerCentral_map_le f α (Subgroup.mem_map_of_mem f hg)

theorem lowerCentral_map_equiv (e : G ≃* H) (α : Ordinal.{v}) :
    (lowerCentral G α).map e.toMonoidHom = lowerCentral H α := by
  apply le_antisymm (lowerCentral_map_le _ _)
  intro x hx
  exact ⟨e.symm x, lowerCentral_mem_map e.symm.toMonoidHom hx, e.apply_symm_apply x⟩

/-- Every transfinite lower central term is characteristic. -/
theorem lowerCentral_characteristic (α : Ordinal.{v}) :
    (lowerCentral G α).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun e => lowerCentral_map_equiv e α

/-- A surjection commutes with the series up to any stage containing its kernel. -/
theorem lowerCentral_comap_eq_of_ker_le (f : G →* H) (hf : Function.Surjective f)
    (α : Ordinal.{v}) (hker : f.ker ≤ lowerCentral G α) :
    (lowerCentral H α).comap f = lowerCentral G α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | succ α ih =>
    by_cases hα : α = 0
    · subst α
      simp
    · have hprev := ih (hker.trans (lowerCentral_succ_le G α))
      have hmap : (lowerCentral G α).map f = lowerCentral H α := by
        rw [← hprev, Subgroup.map_comap_eq_self_of_surjective hf]
      have hstep : (lowerCentral G (Order.succ α)).map f = lowerCentral H (Order.succ α) := by
        rw [lowerCentral_succ G α hα, lowerCentral_succ H α hα,
          Subgroup.map_commutator, hmap, Subgroup.map_top_of_surjective _ hf]
      rw [← hstep, Subgroup.comap_map_eq_self hker]
  | limit α hα ih =>
    rw [lowerCentral_limit H α hα, lowerCentral_limit G α hα, Subgroup.comap_iInf]
    refine iInf_congr fun β => ?_
    rw [Subgroup.comap_iInf]
    exact iInf_congr fun hβ => ih β hβ (hker.trans (lowerCentral_antitone G hβ.le))

theorem lowerCentral_map_eq_of_ker_le (f : G →* H) (hf : Function.Surjective f)
    (α : Ordinal.{v}) (hker : f.ker ≤ lowerCentral G α) :
    (lowerCentral G α).map f = lowerCentral H α := by
  rw [← lowerCentral_comap_eq_of_ker_le f hf α hker,
    Subgroup.map_comap_eq_self_of_surjective hf]

/-- The series of the quotient by a stage is trivial at that stage. -/
theorem lowerCentral_quotient_stage_eq_bot (α : Ordinal.{v}) :
    lowerCentral (G ⧸ lowerCentral G α) α = ⊥ := by
  let q := QuotientGroup.mk' (lowerCentral G α)
  have hq : q.ker = lowerCentral G α := QuotientGroup.ker_mk' _
  rw [← lowerCentral_map_eq_of_ker_le q (QuotientGroup.mk'_surjective _) α hq.le]
  exact (Subgroup.map_eq_bot_iff _).2 hq.ge

/-- The first assertion of Lemma 2.5, allowing an arbitrary successor function
on the index set of the recurrence. -/
theorem eq_one_of_commutator_recurrence
    {ι : Type w} (e : G) (next : ι → ι) (z : ι → G)
    (hz : ∀ i, z i = ⁅e, z (next i)⁆) {α : Ordinal.{v}}
    (hα : lowerCentral G α = ⊥) : ∀ i, z i = 1 := by
  have hstage : ∀ β : Ordinal.{v}, ∀ i, z i ∈ lowerCentral G β := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero => simp
    | succ β ih =>
      by_cases hβ : β = 0
      · subst β
        simp
      · intro i
        rw [lowerCentral_succ G β hβ, Subgroup.commutator_comm, hz i]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top e) (ih (next i))
    | limit β hβ ih =>
      intro i
      rw [lowerCentral_limit G β hβ]
      simpa only [Subgroup.mem_iInf] using fun γ hγ => ih γ hγ i
  intro i
  have hi := hstage α i
  rwa [hα, Subgroup.mem_bot] at hi

/-- A fixed point of the commutator operator lies in every stage. -/
theorem le_lowerCentral_of_commutator_eq (N : Subgroup G)
    (hN : ⁅N, (⊤ : Subgroup G)⁆ = N) (α : Ordinal.{v}) :
    N ≤ lowerCentral G α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | succ α ih =>
    by_cases hα : α = 0
    · subst α
      simp
    · rw [lowerCentral_succ G α hα, ← hN]
      exact Subgroup.commutator_mono ih le_rfl
  | limit α hα ih =>
    rw [lowerCentral_limit G α hα]
    exact le_iInf fun β => le_iInf fun hβ => ih β hβ

/-- A descending series of subgroups must stabilize within the universe of the group. -/
theorem exists_lowerCentral_stable (G : Type u) [Group G] :
    ∃ α : Ordinal.{u}, α ≠ 0 ∧ lowerCentral G (Order.succ α) = lowerCentral G α := by
  by_contra h
  have hstrict : StrictAnti (fun α : Ordinal.{u} => lowerCentral G (Order.succ α)) := by
    intro α β hαβ
    have hstep : lowerCentral G (Order.succ (Order.succ α)) < lowerCentral G (Order.succ α) :=
      lt_of_le_of_ne (lowerCentral_succ_le G _) (fun heq => h ⟨_, by simp, heq⟩)
    have hβ : Order.succ (Order.succ α) ≤ Order.succ β :=
      Order.succ_le_of_lt (Order.succ_lt_succ hαβ)
    exact (lowerCentral_antitone G hβ).trans_lt hstep
  let c := Order.succ (Cardinal.mk (Subgroup G))
  let rank := Ordinal.typein ((· < ·) : c.ord.ToType → c.ord.ToType → Prop)
  have hcard := Cardinal.mk_le_of_injective
    (hstrict.injective.comp (show Function.Injective rank from (Ordinal.typein _).injective))
  rw [Cardinal.mk_ord_toType] at hcard
  exact (not_le_of_gt (Order.lt_succ (Cardinal.mk (Subgroup G)))) hcard

/-- A group is transfinitely nilpotent if a positive lower central stage is trivial. -/
def TransfinitelyNilpotent (G : Type u) [Group G] : Prop :=
  ∃ α : Ordinal.{u}, α ≠ 0 ∧ lowerCentral G α = ⊥

/-- It suffices to rule out nontrivial normal subgroups that are fixed by commutation. -/
theorem transfinitelyNilpotent_of_no_fixed_normal (G : Type u) [Group G]
    (h : ∀ N : Subgroup G, N.Normal → ⁅N, (⊤ : Subgroup G)⁆ = N → N = ⊥) :
    TransfinitelyNilpotent G := by
  obtain ⟨α, hα, hstable⟩ := exists_lowerCentral_stable G
  rw [lowerCentral_succ G α hα] at hstable
  exact ⟨α, hα, h _ inferInstance hstable⟩

/-- The least positive trivial stage of a transfinitely nilpotent group. -/
noncomputable def transfiniteNilpotencyLength (hG : TransfinitelyNilpotent G) : Ordinal.{u} :=
  Ordinal.lt_wf.min {α | α ≠ 0 ∧ lowerCentral G α = ⊥} hG

theorem transfiniteNilpotencyLength_spec (hG : TransfinitelyNilpotent G) :
    transfiniteNilpotencyLength hG ≠ 0 ∧
      lowerCentral G (transfiniteNilpotencyLength hG) = ⊥ :=
  Ordinal.lt_wf.prop_min hG

theorem transfiniteNilpotencyLength_le_iff (hG : TransfinitelyNilpotent G)
    {α : Ordinal.{u}} (hα : α ≠ 0) :
    transfiniteNilpotencyLength hG ≤ α ↔ lowerCentral G α = ⊥ := by
  constructor
  · intro hle
    apply le_antisymm _ bot_le
    rw [← (transfiniteNilpotencyLength_spec hG).2]
    exact lowerCentral_antitone G hle
  · intro hbot
    exact le_of_not_gt (Ordinal.lt_wf.not_lt_min
      {β : Ordinal.{u} | β ≠ 0 ∧ lowerCentral G β = ⊥} ⟨hα, hbot⟩)

theorem lt_transfiniteNilpotencyLength (hG : TransfinitelyNilpotent G)
    {α : Ordinal.{u}} (hα : lowerCentral G α ≠ ⊥) : α < transfiniteNilpotencyLength hG := by
  apply lt_of_not_ge
  intro hle
  apply hα
  exact le_bot_iff.mp ((lowerCentral_antitone G hle).trans (transfiniteNilpotencyLength_spec hG).2.le)

/-- The fixed-point argument used in Lemma 2.1. -/
theorem lowerCentral_eq_bot_of_stable (hG : TransfinitelyNilpotent G)
    {α : Ordinal.{u}} (hα : α ≠ 0)
    (hstable : lowerCentral G (Order.succ α) = lowerCentral G α) :
    lowerCentral G α = ⊥ := by
  obtain ⟨β, _, hβ⟩ := hG
  apply le_antisymm _ bot_le
  rw [← hβ]
  apply le_lowerCentral_of_commutator_eq
  rwa [lowerCentral_succ G α hα] at hstable

/-- Transfinitely nilpotent groups have no nontrivial perfect subgroup
in the ambient subgroup-commutator formulation of Lemma 2.5. -/
theorem subgroup_eq_bot_of_perfect (hG : TransfinitelyNilpotent G)
    (P : Subgroup G) (hP : ⁅P, P⁆ = P) : P = ⊥ := by
  obtain ⟨α, _, hα⟩ := hG
  have hstage : ∀ β : Ordinal.{u}, P ≤ lowerCentral G β := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero => simp
    | succ β ih =>
      by_cases hβ : β = 0
      · subst β
        simp
      · rw [lowerCentral_succ G β hβ, ← hP]
        exact Subgroup.commutator_mono ih le_top
    | limit β hβ ih =>
      rw [lowerCentral_limit G β hβ]
      exact le_iInf fun γ => le_iInf fun hγ => ih γ hγ
  apply le_antisymm _ bot_le
  rw [← hα]
  exact hstage α

end HZFormalization
