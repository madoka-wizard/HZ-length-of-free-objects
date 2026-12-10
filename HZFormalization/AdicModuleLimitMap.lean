import HZFormalization.AdicModuleLimit

/-! # Functoriality and surjectivity of adic module limits -/

namespace HZFormalization

section Filtration
variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {F : ℕ → Submodule R M} {E : ℕ → Submodule R N} {hF : Antitone F} {hE : Antitone E}

theorem moduleFiltrationQuotientMap_natural (f : M →ₗ[R] N)
    (hf : ∀ i, F i ≤ (E i).comap f) {i j : ℕ} (h : i ≤ j) (x : M ⧸ F j) :
    Submodule.factor (hE h) ((F j).mapQ (E j) f (hf j) x) =
      (F i).mapQ (E i) f (hf i) (Submodule.factor (hF h) x) := by
  obtain ⟨z, rfl⟩ := (F j).mkQ_surjective x
  rfl

/-- A filtered linear map induces a linear map of the inverse limits. -/
def moduleFiltrationLimitMap (f : M →ₗ[R] N) (hf : ∀ i, F i ≤ (E i).comap f) :
    moduleFiltrationLimit F hF →ₗ[R] moduleFiltrationLimit E hE where
  toFun x := ⟨fun i => (F i).mapQ (E i) f (hf i) (x.val i), fun i j h => by
    dsimp only
    rw [moduleFiltrationQuotientMap_natural (hF := hF) (hE := hE) f hf h, x.property i j h]⟩
  map_add' x y := Subtype.ext (funext fun n => map_add ((F n).mapQ (E n) f (hf n)) (x.val n) (y.val n))
  map_smul' r x := Subtype.ext (funext fun n => map_smul ((F n).mapQ (E n) f (hf n)) r (x.val n))

@[simp] theorem moduleFiltrationLimitMap_unit (f : M →ₗ[R] N) (hf : ∀ i, F i ≤ (E i).comap f)
    (x : M) :
    moduleFiltrationLimitMap (hF := hF) (hE := hE) f hf (moduleFiltrationLimitUnit F hF x) =
      moduleFiltrationLimitUnit E hE (f x) := rfl

private theorem moduleFiltrationLimitMap_lift_next (f : M →ₗ[R] N)
    (hf : ∀ i, F i ≤ (E i).comap f) (hmap : ∀ i, (F i).map f = E i)
    (n : ℕ) (a : M ⧸ F n) (b : N ⧸ E (n + 1))
    (hab : (F n).mapQ (E n) f (hf n) a = Submodule.factor (hE (Nat.le_succ n)) b) :
    ∃ c : M ⧸ F (n + 1), (F (n + 1)).mapQ (E (n + 1)) f (hf (n + 1)) c = b ∧
      Submodule.factor (hF (Nat.le_succ n)) c = a := by
  obtain ⟨x, rfl⟩ := (F n).mkQ_surjective a
  obtain ⟨y, rfl⟩ := (E (n + 1)).mkQ_surjective b
  have hxy : f x - y ∈ E n :=
    (Submodule.Quotient.eq (E n)).mp hab
  rw [← hmap n] at hxy
  obtain ⟨z, hz, heq⟩ := hxy
  refine ⟨(F (n + 1)).mkQ (x - z), ?_, ?_⟩
  · change (E (n + 1)).mkQ (f (x - z)) = (E (n + 1)).mkQ y
    rw [map_sub, heq, sub_sub_cancel]
  · change (F n).mkQ (x - z) = (F n).mkQ x
    have hz' : (F n).mkQ z = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [map_sub, hz', sub_zero]

/-- A surjection which maps each filtration term onto the corresponding
target term induces a surjection of countable filtration limits. -/
theorem moduleFiltrationLimitMap_surjective (f : M →ₗ[R] N) (hf : ∀ i, F i ≤ (E i).comap f)
    (hsurj : Function.Surjective f) (hmap : ∀ i, (F i).map f = E i) :
    Function.Surjective (moduleFiltrationLimitMap (hF := hF) (hE := hE) f hf) := by
  classical
  intro y
  let S (n : ℕ) := {x : M ⧸ F n // (F n).mapQ (E n) f (hf n) x = y.val n}
  have h₀ : Nonempty (S 0) := by
    obtain ⟨z, hz⟩ := (E 0).mkQ_surjective (y.val 0)
    obtain ⟨x, rfl⟩ := hsurj z
    exact ⟨⟨(F 0).mkQ x, hz⟩⟩
  have hnext (n : ℕ) (x : S n) : ∃ z : S (n + 1),
      Submodule.factor (hF (Nat.le_succ n)) z.val = x.val := by
    obtain ⟨z, hz, hzx⟩ := moduleFiltrationLimitMap_lift_next (hF := hF) (hE := hE)
      f hf hmap n x.val (y.val (n + 1)) (x.property.trans (y.property n (n + 1) (Nat.le_succ n)).symm)
    exact ⟨⟨z, hz⟩, hzx⟩
  let x : ∀ n, S n := Nat.rec h₀.some (fun n z => (hnext n z).choose)
  have hsucc (n : ℕ) : Submodule.factor (hF (Nat.le_succ n)) (x (n + 1)).val = (x n).val :=
    (hnext n (x n)).choose_spec
  have hcompat (i j : ℕ) (h : i ≤ j) : Submodule.factor (hF h) (x j).val = (x i).val := by
    induction h with
    | refl =>
      obtain ⟨a, ha⟩ := (F i).mkQ_surjective (x i).val
      rw [← ha, Submodule.factor_mk]
    | step h ih =>
      rw [← Submodule.factor_comp_apply (hF (Nat.le_succ _)) (hF h), hsucc, ih]
  exact ⟨⟨fun n => (x n).val, hcompat⟩, Subtype.ext (funext fun n => (x n).property)⟩

end Filtration

section Adic
variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (I : Ideal R)

private theorem adicModuleLimitMap_mem (f : M →ₗ[R] N) (i : ℕ) :
    I ^ i • (⊤ : Submodule R M) ≤ (I ^ i • (⊤ : Submodule R N)).comap f := by
  apply Submodule.map_le_iff_le_comap.mp
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

/-- The induced map between adic limits of left modules. -/
def adicModuleLimitMap (f : M →ₗ[R] N) : AdicModuleLimit I M →ₗ[R] AdicModuleLimit I N :=
  moduleFiltrationLimitMap f (adicModuleLimitMap_mem I f)

@[simp] theorem adicModuleLimitMap_unit (f : M →ₗ[R] N) (x : M) :
    adicModuleLimitMap I f (adicModuleLimitUnit I M x) = adicModuleLimitUnit I N (f x) := rfl

/-- The countable adic module limit preserves surjections. -/
theorem adicModuleLimitMap_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Surjective (adicModuleLimitMap I f) := by
  apply moduleFiltrationLimitMap_surjective f (adicModuleLimitMap_mem I f) hf
  intro i
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]

end Adic

end HZFormalization
