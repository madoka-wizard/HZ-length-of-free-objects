import HZFormalization.ZetaDepth

/-! # Constructing compatible prescribed lifts with increasing depths -/

namespace HZFormalization.SequentialGroupLimit

variable {G E A : Type*} [Group G] [Group E] [Group A]
variable {X : ℕ → Type*} [∀ i, Group (X i)] (t : Transition X)

/-- Successive lifting steps with prescribed depths assemble to a single map into the limit. -/
theorem exists_zetaLimit_lift {η : G →* E} {ζ : G →* A}
    (hid : ∀ i (x : X i), t (le_refl i) x = x)
    (hcomp : ∀ i j k (h : i ≤ j) (h' : j ≤ k) (x : X k), t h (t h' x) = t (h.trans h') x)
    (σ : ∀ i, A →* X i) (hσ : ∀ i j (h : i ≤ j), (t h).comp (σ j) = σ i)
    (α : ℕ → Ordinal.{v}) (f₀ : E →* X 0) (hζ₀ : IsZetaMap η ζ (σ 0) f₀)
    (hd₀ : HasLowerCentralDepth f₀ (α 0))
    (hstep : ∀ i (f : E →* X i), IsZetaMap η ζ (σ i) f → HasLowerCentralDepth f (α i) →
      ∃ f' : E →* X (i + 1), IsZetaMap η ζ (σ (i + 1)) f' ∧
        HasLowerCentralDepth f' (α (i + 1)) ∧ (t (Nat.le_succ i)).comp f' = f) :
    ∃ l : E →* Limit t, IsZetaMap η ζ (assemble t σ hσ) l ∧
      HasLowerCentralDepth l (⨆ i, α i) ∧ (proj t 0).comp l = f₀ := by
  classical
  let Fiber (i : ℕ) := {f : E →* X i // IsZetaMap η ζ (σ i) f ∧ HasLowerCentralDepth f (α i)}
  let choose (i : ℕ) (f : Fiber i) := hstep i f.val f.property.1 f.property.2
  let F : ∀ i, Fiber i := Nat.rec ⟨f₀, hζ₀, hd₀⟩ fun i f =>
    ⟨(choose i f).choose, (choose i f).choose_spec.1, (choose i f).choose_spec.2.1⟩
  have hsucc (i : ℕ) : (t (Nat.le_succ i)).comp (F (i + 1)).val = (F i).val :=
    (choose i (F i)).choose_spec.2.2
  have hF (i j : ℕ) (h : i ≤ j) : (t h).comp (F j).val = (F i).val := by
    apply MonoidHom.ext
    intro x
    change t h ((F j).val x) = (F i).val x
    induction h with
    | refl => exact hid _ _
    | @step j h ih =>
      rw [← hcomp i j (j + 1) h (Nat.le_succ j)]
      exact (congrArg (t h) (DFunLike.congr_fun (hsucc j) x)).trans ih
  let l := assemble t (fun i => (F i).val) hF
  have hl := assemble_isZetaMap_depth t σ hσ (fun i => (F i).val) hF
    (fun i => (F i).property.1) α (fun i => (F i).property.2)
  exact ⟨l, hl.1, hl.2, rfl⟩

end HZFormalization.SequentialGroupLimit
