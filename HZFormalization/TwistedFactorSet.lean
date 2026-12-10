import HZFormalization.ActionCocycle

/-! # Factor sets for a quotient of the coefficient module -/

namespace HZFormalization

variable {H M Q : Type*} [Group H] [AddCommGroup M] [AddCommGroup Q]

/-- A set section of a coefficient map which sends zero to zero. -/
structure NormalizedAddSection (q : M →+ Q) where
  lift : Q → M
  right_inv : Function.RightInverse lift q
  zero : lift 0 = 0

/-- A surjective coefficient map admits a section normalized at zero. -/
noncomputable def NormalizedAddSection.ofSurjective (q : M →+ Q) (hq : Function.Surjective q) :
    NormalizedAddSection q := by
  classical
  refine ⟨fun x => if x = 0 then 0 else (hq x).choose, ?_, ?_⟩
  · intro x
    dsimp only
    split_ifs with hx
    · exact (map_zero q).trans hx.symm
    · exact (hq x).choose_spec
  · exact if_pos rfl

namespace TwistedFactorSet

variable {ρ : H →* AddAut M} {τ : H →* AddAut Q} (c : ActionCocycle ρ)
  (q : M →+ Q) (hq : ∀ h m, q (ρ h m) = τ h (q m)) (s : NormalizedAddSection q)

local notation "X" => TwistedExtension c
local notation "Y" => TwistedExtension (c.map q hq)

/-- The additive defect of the normalized section of the quotient twisted extension. -/
def defect (x y : Y) : M :=
  s.lift x.coefficient + ρ x.base (s.lift y.coefficient) + c.value x.base y.base - s.lift (x * y).coefficient

theorem defect_mem_ker (x y : Y) : q (defect c q hq s x y) = 0 := by
  rw [defect, map_sub, map_add, map_add, hq, s.right_inv, s.right_inv, s.right_inv]
  exact sub_self _

@[simp] theorem defect_one_left (x : Y) : defect c q hq s 1 x = 0 := by
  rw [defect, one_mul, TwistedExtension.one_coefficient, TwistedExtension.one_base, s.zero, map_one,
    AddAut.one_apply, c.one_left, zero_add, add_zero, sub_self]

@[simp] theorem defect_one_right (x : Y) : defect c q hq s x 1 = 0 := by
  rw [defect, mul_one, TwistedExtension.one_coefficient, TwistedExtension.one_base, s.zero, map_zero,
    c.one_right, add_zero, add_zero, sub_self]

theorem defect_cocycle (x y z : Y) :
    ρ x.base (defect c q hq s y z) + defect c q hq s x (y * z) =
      defect c q hq s x y + defect c q hq s (x * y) z := by
  simp only [defect, TwistedExtension.mul_base, map_sub, map_add, map_mul, AddAut.mul_apply, mul_assoc]
  calc
    _ = s.lift x.coefficient + ρ x.base (s.lift y.coefficient) + ρ x.base (ρ y.base (s.lift z.coefficient)) -
          s.lift (x * (y * z)).coefficient + (ρ x.base (c.value y.base z.base) + c.value x.base (y.base * z.base)) := by
      abel
    _ = _ := by rw [c.cocycle]; abel

variable {A : Type*} [Group A] (σ : A →* H) (hc : ∀ a b, c.value (σ a) (σ b) = 0)

include hc in
theorem defect_sigma (a b : A) :
    defect c q hq s (⟨0, σ a⟩ : Y) (⟨0, σ b⟩ : Y) = 0 := by
  have h : ((⟨0, σ a⟩ : Y) * (⟨0, σ b⟩ : Y)).coefficient = 0 := by
    change 0 + τ (σ a) 0 + q (c.value (σ a) (σ b)) = 0
    rw [map_zero, hc, map_zero, zero_add, add_zero]
  change s.lift 0 + ρ (σ a) (s.lift 0) + c.value (σ a) (σ b) - s.lift _ = 0
  rw [h, s.zero, map_zero, hc, zero_add, add_zero, sub_self]

section Pullback

variable {P : Type*} [AddCommGroup P] (π : H →* AddAut P) (i : P →+ M)
  (hi : Function.Injective i) (hiAct : ∀ h p, i (π h p) = ρ h (i p))
  (hpre : ∀ x y, ∃ p : P, i p = defect c q hq s x y)

/-- The normalized factor set valued in a smaller module containing the defects. -/
noncomputable def cocycle : ActionCocycle (π.comp (TwistedExtension.projection (c.map q hq))) where
  value x y := (hpre x y).choose
  one_left x := by
    apply hi
    rw [(hpre 1 x).choose_spec, defect_one_left, map_zero]
  one_right x := by
    apply hi
    rw [(hpre x 1).choose_spec, defect_one_right, map_zero]
  cocycle x y z := by
    apply hi
    change i (π x.base ((hpre y z).choose) + (hpre x (y * z)).choose) =
      i ((hpre x y).choose + (hpre (x * y) z).choose)
    rw [map_add, map_add, hiAct, (hpre y z).choose_spec, (hpre x (y * z)).choose_spec,
      (hpre x y).choose_spec, (hpre (x * y) z).choose_spec]
    exact defect_cocycle c q hq s x y z

theorem cocycle_value (x y : Y) : i ((cocycle c q hq s π i hi hiAct hpre).value x y) = defect c q hq s x y :=
  (hpre x y).choose_spec

include hc in
theorem cocycle_sigma (a b : A) :
    (cocycle c q hq s π i hi hiAct hpre).value (⟨0, σ a⟩ : Y) (⟨0, σ b⟩ : Y) = 0 := by
  apply hi
  rw [cocycle_value, defect_sigma c q hq s σ hc, map_zero]

end Pullback

section Comparison

variable {K : Type*} [AddCommGroup K] (κ : H →* AddAut K) (i : K →+ M)
  (hi : Function.Injective i) (hiAct : ∀ h k, i (κ h k) = ρ h (i k))
  (hker : ∀ m, q m = 0 ↔ ∃ k : K, i k = m)
  (c' : ActionCocycle (κ.comp (TwistedExtension.projection (c.map q hq))))
  (hc' : ∀ x y, i (c'.value x y) = defect c q hq s x y)

include hker in
private theorem q_i (k : K) : q (i k) = 0 := (hker _).mpr ⟨k, rfl⟩

/-- Add the chosen representative of the quotient coefficient to the kernel coefficient. -/
def comparisonHom : TwistedExtension c' →* X where
  toFun x := ⟨i x.coefficient + s.lift x.base.coefficient, x.base.base⟩
  map_one' := by
    apply TwistedExtension.ext
    · change i 0 + s.lift 0 = 0
      rw [map_zero, s.zero, add_zero]
    · rfl
  map_mul' x y := by
    apply TwistedExtension.ext
    · change i (x.coefficient + κ x.base.base y.coefficient + c'.value x.base y.base) +
          s.lift (x.base * y.base).coefficient =
        i x.coefficient + s.lift x.base.coefficient +
          ρ x.base.base (i y.coefficient + s.lift y.base.coefficient) + c.value x.base.base y.base.base
      rw [map_add, map_add, map_add, hiAct, hc', defect]
      abel
    · rfl

include hker in
theorem comparisonHom_over (x : TwistedExtension c') :
    TwistedExtension.mapCoefficients q hq (fun _ _ => rfl) (comparisonHom c q hq s κ i hiAct c' hc' x) = x.base := by
  apply TwistedExtension.ext
  · change q (i x.coefficient + s.lift x.base.coefficient) = x.base.coefficient
    rw [map_add, q_i q i hker, zero_add, s.right_inv]
  · rfl

/-- The original extension is isomorphic over the quotient to the extension defined by the factor set. -/
noncomputable def comparisonEquiv : TwistedExtension c' ≃* X :=
  MulEquiv.ofBijective (comparisonHom c q hq s κ i hiAct c' hc') (by
    constructor
    · intro x y hxy
      have hb : x.base = y.base := by
        rw [← comparisonHom_over c q hq s κ i hiAct hker c' hc' x,
          ← comparisonHom_over c q hq s κ i hiAct hker c' hc' y, hxy]
      apply TwistedExtension.ext _ hb
      apply hi
      have h := congrArg TwistedExtension.coefficient hxy
      change i x.coefficient + s.lift x.base.coefficient = i y.coefficient + s.lift y.base.coefficient at h
      rw [hb] at h
      exact add_right_cancel h
    · intro x
      have h : q (x.coefficient - s.lift (q x.coefficient)) = 0 := by
        rw [map_sub, s.right_inv, sub_self]
      obtain ⟨k, hk⟩ := (hker _).mp h
      refine ⟨⟨k, ⟨q x.coefficient, x.base⟩⟩, TwistedExtension.ext ?_ rfl⟩
      change i k + s.lift (q x.coefficient) = x.coefficient
      rw [hk, sub_add_cancel])

theorem comparisonEquiv_over (x : TwistedExtension c') :
    TwistedExtension.mapCoefficients q hq (fun _ _ => rfl) (comparisonEquiv c q hq s κ i hi hiAct hker c' hc' x) =
      x.base := comparisonHom_over c q hq s κ i hiAct hker c' hc' x

theorem comparisonEquiv_sigma (a : A) :
    comparisonEquiv c q hq s κ i hi hiAct hker c' hc' ⟨0, ⟨0, σ a⟩⟩ = (⟨0, σ a⟩ : X) := by
  apply TwistedExtension.ext
  · change i 0 + s.lift 0 = 0
    rw [map_zero, s.zero, add_zero]
  · rfl

end Comparison
end TwistedFactorSet
end HZFormalization
