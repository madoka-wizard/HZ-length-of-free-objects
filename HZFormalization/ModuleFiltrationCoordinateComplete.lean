import HZFormalization.AdicModuleLimitExact

/-! # Completeness for filtrations by initial coordinates -/

namespace HZFormalization

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]

/-- If a module is additively a product of its coordinates, the filtration
by vanishing of initial coordinates is complete. The ring action only has
to preserve each term of the filtration. -/
theorem moduleFiltrationLimitUnit_bijective_of_coordinates
    (e : M ≃+ ∀ i, V i)
    (F : ℕ → Submodule R M) (hF : Antitone F)
    (hmem : ∀ n x, x ∈ F n ↔ ∀ i < n, e x i = 0) :
    Function.Bijective (moduleFiltrationLimitUnit F hF) := by
  classical
  have hcoord {x y : M} {i : ℕ} (h : (F (i + 1)).mkQ x = (F (i + 1)).mkQ y) :
      e x i = e y i := by
    have hxy : x - y ∈ F (i + 1) := (Submodule.Quotient.eq _).mp h
    have hz := (hmem (i + 1) (x - y)).mp hxy i (Nat.lt_succ_self i)
    rw [map_sub, Pi.sub_apply] at hz
    exact sub_eq_zero.mp hz
  constructor
  · intro x y h
    apply e.injective
    funext i
    apply hcoord
    exact congrArg (fun z : moduleFiltrationLimit F hF => z.val (i + 1)) h
  · intro y
    choose a ha using fun n => (F n).mkQ_surjective (y.val n)
    have hcompat (i n : ℕ) (h : i ≤ n) : (F i).mkQ (a n) = (F i).mkQ (a i) := by
      calc
        (F i).mkQ (a n) = Submodule.factor (hF h) ((F n).mkQ (a n)) := rfl
        _ = y.val i := by rw [ha]; exact y.property i n h
        _ = (F i).mkQ (a i) := (ha i).symm
    let x := e.symm (fun i => e (a (i + 1)) i)
    refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
    change (F n).mkQ x = y.val n
    rw [← ha n]
    apply (Submodule.Quotient.eq (F n)).mpr
    apply (hmem n (x - a n)).mpr
    intro i hi
    rw [map_sub, Pi.sub_apply]
    dsimp only [x]
    rw [e.apply_symm_apply]
    exact sub_eq_zero.mpr ((hcoord (hcompat (i + 1) n (Nat.succ_le_of_lt hi))).symm)

end HZFormalization
