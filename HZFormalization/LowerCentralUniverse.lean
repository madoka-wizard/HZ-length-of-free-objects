import HZFormalization.IteratedResidual

/-! # Lower central terms and lengths across universes -/

universe u v w

namespace HZFormalization

variable (G : Type u) [Group G]

/-- Lifting the indexing ordinal leaves the lower central term unchanged. -/
theorem lowerCentral_lift (α : Ordinal.{v}) :
    lowerCentral G (Ordinal.lift.{w} α) = lowerCentral G α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | succ α ih =>
    rw [Ordinal.lift_succ]
    by_cases hα : α = 0
    · subst α
      simp
    · have hl : Ordinal.lift.{w} α ≠ 0 :=
        fun h => hα (Ordinal.lift_inj.mp (h.trans Ordinal.lift_zero.symm))
      rw [lowerCentral_succ G _ hl, lowerCentral_succ G _ hα, ih]
  | limit α hα ih =>
    rw [lowerCentral_limit G _ (Ordinal.isSuccLimit_lift.mpr hα), lowerCentral_limit G α hα]
    ext x
    simp only [Subgroup.mem_iInf]
    constructor
    · intro hx β hβ
      rw [← ih β hβ]
      exact hx (Ordinal.lift.{w} β) (Ordinal.lift_lt.mpr hβ)
    · intro hx β hβ
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.lt_lift_iff.mp hβ
      rw [ih γ hγ]
      exact hx γ hγ

/-- The first infinite term is independent of the ordinal universe. -/
theorem lowerCentral_omega0_universe :
    lowerCentral G Ordinal.omega0.{v} = lowerCentral G Ordinal.omega0.{w} := by
  have hv : lowerCentral G (Ordinal.lift.{w} Ordinal.omega0.{v}) = lowerCentral G Ordinal.omega0.{v} :=
    lowerCentral_lift G _
  have hw : lowerCentral G (Ordinal.lift.{v} Ordinal.omega0.{w}) = lowerCentral G Ordinal.omega0.{w} :=
    lowerCentral_lift G _
  rw [Ordinal.lift_omega0] at hv hw
  exact hv.symm.trans hw

variable {G} {H : Type v} [Group H]

/-- Homomorphisms preserve every iterated nilpotent residual. -/
theorem iteratedResidual_map_le (f : G →* H) (k : ℕ) :
    (iteratedResidual G k).map f ≤ iteratedResidual H k := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
    let Q := iteratedResidual G k
    let P := iteratedResidual H k
    let fQ : Q →* P := (f.comp Q.subtype).codRestrict P
      (fun x => ih (Subgroup.mem_map_of_mem f x.property))
    rintro _ ⟨x, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨fQ q, ?_, rfl⟩
    rw [lowerCentral_omega0_universe.{v, v, u} P]
    exact lowerCentral_mem_map fQ hq

/-- The iterated residuals are preserved by group isomorphisms across universes. -/
theorem iteratedResidual_map_mulEquiv (e : G ≃* H) (k : ℕ) :
    (iteratedResidual G k).map e.toMonoidHom = iteratedResidual H k := by
  induction k with
  | zero => exact Subgroup.map_top_of_surjective _ e.surjective
  | succ k ih =>
    let Q := iteratedResidual G k
    let P := iteratedResidual H k
    let e' : Q ≃* P := (Q.equivMapOfInjective e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr ih)
    change ((lowerCentral Q Ordinal.omega0.{u}).map Q.subtype).map e.toMonoidHom =
      (lowerCentral P Ordinal.omega0.{v}).map P.subtype
    calc
      _ = ((lowerCentral Q Ordinal.omega0.{u}).map e'.toMonoidHom).map P.subtype := by
        rw [Subgroup.map_map, Subgroup.map_map]
        rfl
      _ = _ := by
        rw [lowerCentral_map_equiv]
        exact congrArg (Subgroup.map P.subtype) (lowerCentral_omega0_universe P)

private theorem transfiniteNilpotencyLength_lift_le_of_equiv (e : G ≃* H)
    (hG : TransfinitelyNilpotent G) (hH : TransfinitelyNilpotent H) :
    Ordinal.lift.{v} (transfiniteNilpotencyLength hG) ≤ Ordinal.lift.{u} (transfiniteNilpotencyLength hH) := by
  by_contra! h
  obtain ⟨β, hβ, heq⟩ := Ordinal.lt_lift_iff.mp h
  have hβne : β ≠ 0 := by
    intro hz
    have he : Ordinal.lift.{u} (transfiniteNilpotencyLength hH) = Ordinal.lift.{u} (0 : Ordinal.{v}) := by
      rw [← heq, hz, Ordinal.lift_zero, Ordinal.lift_zero]
    exact (transfiniteNilpotencyLength_spec hH).1 (Ordinal.lift_inj.mp he)
  have hg : lowerCentral G (Ordinal.lift.{v} β) = lowerCentral G β := lowerCentral_lift G β
  have hh : lowerCentral H (Ordinal.lift.{u} (transfiniteNilpotencyLength hH)) = ⊥ :=
    (lowerCentral_lift H _).trans (transfiniteNilpotencyLength_spec hH).2
  have hbot : lowerCentral G β = ⊥ := by
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [Subgroup.map_bot, ← hg, lowerCentral_map_equiv, heq]
    exact hh
  exact (not_lt_of_ge ((transfiniteNilpotencyLength_le_iff hG hβne).mpr hbot)) hβ

/-- The least trivial stages of isomorphic groups agree in a common ordinal universe. -/
theorem transfiniteNilpotencyLength_lift_eq_of_equiv (e : G ≃* H)
    (hG : TransfinitelyNilpotent G) (hH : TransfinitelyNilpotent H) :
    Ordinal.lift.{v} (transfiniteNilpotencyLength hG) = Ordinal.lift.{u} (transfiniteNilpotencyLength hH) :=
  le_antisymm (transfiniteNilpotencyLength_lift_le_of_equiv e hG hH)
    (transfiniteNilpotencyLength_lift_le_of_equiv e.symm hH hG)

end HZFormalization
