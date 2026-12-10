import Mathlib.Algebra.Module.Projective

/-! # Projectivity from a countable split exhaustion -/

namespace HZFormalization

/-- An increasing exhaustive sequence of projective submodules gives a projective module
when every successive inclusion splits. -/
theorem projective_of_split_exhaustion {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (Z : ℕ → Submodule R M) (hmono : Monotone Z) (hcover : ∀ x : M, ∃ n, x ∈ Z n)
    (r : ∀ n, Z (n + 1) →ₗ[R] Z n)
    (hr : ∀ n, (r n).comp (Submodule.inclusion (hmono (Nat.le_succ n))) = LinearMap.id)
    [∀ n, Module.Projective R (Z n)] : Module.Projective R M := by
  classical
  apply Module.Projective.of_lifting_property
  intro X Y _ _ _ _ f g hf
  let e (n : ℕ) : Z n →ₗ[R] Z (n + 1) := Submodule.inclusion (hmono (Nat.le_succ n))
  let h (n : ℕ) : Z n →ₗ[R] X :=
    Classical.choose (Module.projective_lifting_property f (g.comp (Z n).subtype) hf)
  have h_lift (n : ℕ) (z : Z n) : f (h n z) = g (z : M) :=
    DFunLike.congr_fun
      (Classical.choose_spec (Module.projective_lifting_property f (g.comp (Z n).subtype) hf)) z
  let L : ∀ n, Z n →ₗ[R] X := Nat.rec (motive := fun n => Z n →ₗ[R] X) (h 0)
    (fun n l => h (n + 1) + (l - (h (n + 1)).comp (e n)).comp (r n))
  have hL (n : ℕ) (z : Z n) : f (L n z) = g (z : M) := by
    induction n with
    | zero => exact h_lift 0 z
    | succ n ih =>
      change f (h (n + 1) z + (L n (r n z) - h (n + 1) (e n (r n z)))) = _
      rw [map_add, map_sub, h_lift, ih, h_lift]
      change g (z : M) + (g (r n z : M) - g (r n z : M)) = _
      rw [sub_self, add_zero]
  have hL_step (n : ℕ) (z : Z n) : L (n + 1) (e n z) = L n z := by
    have hz : r n (e n z) = z := DFunLike.congr_fun (hr n) z
    change h (n + 1) (e n z) + (L n (r n (e n z)) - h (n + 1) (e n (r n (e n z)))) = _
    rw [hz, add_comm, sub_add_cancel]
  have hL_le {n m : ℕ} (hnm : n ≤ m) (z : Z n) :
      L m (Submodule.inclusion (hmono hnm) z) = L n z := by
    induction hnm with
    | refl => rfl
    | @step m hnm ih =>
      exact (hL_step m (Submodule.inclusion (hmono hnm) z)).trans ih
  let idx (x : M) := Classical.choose (hcover x)
  have hidx (x : M) : x ∈ Z (idx x) := Classical.choose_spec (hcover x)
  let u (x : M) := L (idx x) ⟨x, hidx x⟩
  have hu (n : ℕ) (x : M) (hx : x ∈ Z n) : u x = L n ⟨x, hx⟩ := by
    have h₁ := hL_le (le_max_left (idx x) n) (⟨x, hidx x⟩ : Z (idx x))
    have h₂ := hL_le (le_max_right (idx x) n) (⟨x, hx⟩ : Z n)
    exact h₁.symm.trans h₂
  refine ⟨{ toFun := u, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    let n := max (idx x) (idx y)
    have hx : x ∈ Z n := hmono (le_max_left (idx x) (idx y)) (hidx x)
    have hy : y ∈ Z n := hmono (le_max_right (idx x) (idx y)) (hidx y)
    rw [hu n (x + y) ((Z n).add_mem hx hy), hu n x hx, hu n y hy]
    exact (L n).map_add (⟨x, hx⟩ : Z n) ⟨y, hy⟩
  · intro a x
    rw [hu (idx x) (a • x) ((Z (idx x)).smul_mem a (hidx x))]
    exact (L (idx x)).map_smul a (⟨x, hidx x⟩ : Z (idx x))
  · apply LinearMap.ext
    intro x
    exact hL (idx x) ⟨x, hidx x⟩

end HZFormalization
