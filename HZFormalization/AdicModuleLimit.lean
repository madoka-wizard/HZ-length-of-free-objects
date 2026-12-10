import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! # Adic module limits over possibly noncommutative rings -/

namespace HZFormalization

section Filtration
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Compatible tuples in the quotient modules of a descending filtration. -/
def moduleFiltrationLimit (F : ℕ → Submodule R M) (hF : Antitone F) :
    Submodule R (∀ n : ℕ, M ⧸ F n) where
  carrier := {x | ∀ i j (h : i ≤ j), Submodule.factor (hF h) (x j) = x i}
  zero_mem' := fun i j h => map_zero (Submodule.factor (hF h))
  add_mem' := by
    intro x y hx hy i j h
    change Submodule.factor (hF h) (x j + y j) = x i + y i
    rw [map_add, hx i j h, hy i j h]
  smul_mem' := by
    intro r x hx i j h
    change Submodule.factor (hF h) (r • x j) = r • x i
    rw [map_smul, hx i j h]

/-- The canonical linear map to the inverse limit of the filtration quotients. -/
def moduleFiltrationLimitUnit (F : ℕ → Submodule R M) (hF : Antitone F) :
    M →ₗ[R] moduleFiltrationLimit F hF where
  toFun x := ⟨fun n => (F n).mkQ x, fun _ _ h => Submodule.factor_mk (hF h) x⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (F n).mkQ x y)
  map_smul' r x := Subtype.ext (funext fun n => map_smul (F n).mkQ r x)

@[simp] theorem moduleFiltrationLimitUnit_apply_val (F : ℕ → Submodule R M) (hF : Antitone F)
    (x : M) (n : ℕ) : (moduleFiltrationLimitUnit F hF x).val n = (F n).mkQ x := rfl

end Filtration

section Adic
variable {R : Type*} [Ring R] (I : Ideal R)
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- The inverse limit of quotients of a left module by the powers of an ideal. -/
abbrev AdicModuleLimit :=
  moduleFiltrationLimit (fun n => I ^ n • (⊤ : Submodule R M))
    (fun _ _ h => Submodule.pow_smul_top_le I M h)

/-- The canonical linear map to the adic module limit. -/
abbrev adicModuleLimitUnit : M →ₗ[R] AdicModuleLimit I M :=
  moduleFiltrationLimitUnit (fun n => I ^ n • (⊤ : Submodule R M)) _

end Adic

end HZFormalization
