import HZFormalization.CentralLocality
import HZFormalization.LowerCentral
import HZFormalization.SequentialGroupLimit

/-! # Maps under a distinguished retraction and their lower central depth -/

namespace HZFormalization

open scoped commutatorElement

variable {G E A H K : Type*} [Group G] [Group E] [Group A] [Group H] [Group K]

/-- The condition that a map extends the prescribed map through the distinguished group. -/
def IsZetaMap (η : G →* E) (ζ : G →* A) (σ : A →* H) (f : E →* H) : Prop :=
  f.comp η = σ.comp ζ

/-- The map kills the specified term of the transfinite lower central series. -/
def HasLowerCentralDepth (f : E →* H) (α : Ordinal.{v}) : Prop := lowerCentral E α ≤ f.ker

theorem IsZetaMap.postcomp {η : G →* E} {ζ : G →* A} {σ : A →* H} {σ' : A →* K} {f : E →* H}
    (hf : IsZetaMap η ζ σ f) (p : H →* K) (hp : p.comp σ = σ') : IsZetaMap η ζ σ' (p.comp f) := by
  unfold IsZetaMap at *
  rw [MonoidHom.comp_assoc, hf, ← MonoidHom.comp_assoc, hp]

theorem HasLowerCentralDepth.postcomp {f : E →* H} {α : Ordinal.{v}} (hf : HasLowerCentralDepth f α)
    (p : H →* K) : HasLowerCentralDepth (p.comp f) α := by
  intro x hx
  have h : f x = 1 := hf hx
  change p (f x) = 1
  rw [h, map_one]

theorem HasLowerCentralDepth.mono {f : E →* H} {α β : Ordinal.{v}} (hf : HasLowerCentralDepth f α) (h : α ≤ β) :
    HasLowerCentralDepth f β := (lowerCentral_antitone E h).trans hf

section CentralLift

variable {G E A X Y : Type u} [Group G] [Group E] [Group A] [Group X] [Group Y]

/-- Lemma 6.3(1). A central lift under the prescribed map gains one lower central stage. -/
theorem exists_zetaLift_of_central_kernel {η : G →* E} (hη : IsHZMap η) (ζ : G →* A)
    (σX : A →* X) (σY : A →* Y) (p : X →* Y) (hp : p.comp σX = σY)
    (hsurj : Function.Surjective p) (hcentral : p.ker ≤ Subgroup.center X)
    (f : E →* Y) (hf : IsZetaMap η ζ σY f) (α : Ordinal.{v}) (hα : α ≠ 0)
    (hd : HasLowerCentralDepth f α) :
    ∃ l : E →* X, IsZetaMap η ζ σX l ∧ p.comp l = f ∧ HasLowerCentralDepth l (α + 1) := by
  have hprescribed : p.comp (σX.comp ζ) = f.comp η := by
    rw [← MonoidHom.comp_assoc, hp]
    exact hf.symm
  obtain ⟨l, ⟨hζ, hl⟩, _⟩ := existsUnique_lift_of_HZMap_central_ker p hsurj hcentral η hη f
    (σX.comp ζ) hprescribed
  refine ⟨l, hζ, hl, ?_⟩
  have hcen (x : E) (hx : x ∈ lowerCentral E α) : l x ∈ Subgroup.center X := by
    apply hcentral
    change p (l x) = 1
    exact (DFunLike.congr_fun hl x).trans (hd hx)
  change lowerCentral E (Order.succ α) ≤ l.ker
  rw [lowerCentral_succ E α hα]
  apply Subgroup.commutator_le.mpr
  intro x hx y _
  change l ⁅x, y⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp (hcen x hx)) (l y)).symm

end CentralLift

namespace SequentialGroupLimit

variable {X : ℕ → Type*} [∀ i, Group (X i)] (t : Transition X)

/-- Assemble a compatible family of homomorphisms into the sequential inverse limit. -/
def assemble (f : ∀ i, E →* X i) (hf : ∀ i j (h : i ≤ j), (t h).comp (f j) = f i) : E →* Limit t where
  toFun x := ⟨fun i => f i x, fun i j h => DFunLike.congr_fun (hf i j h) x⟩
  map_one' := Subtype.ext (funext fun i => map_one (f i))
  map_mul' x y := Subtype.ext (funext fun i => map_mul (f i) x y)

@[simp] theorem proj_assemble (f : ∀ i, E →* X i) (hf) (i : ℕ) (x : E) :
    proj t i (assemble t f hf x) = f i x := rfl

/-- Lemma 6.3(2). The limit of compatible prescribed maps has depth at least the supremum. -/
theorem assemble_isZetaMap_depth {η : G →* E} {ζ : G →* A} (σ : ∀ i, A →* X i)
    (hσ : ∀ i j (h : i ≤ j), (t h).comp (σ j) = σ i)
    (f : ∀ i, E →* X i) (hf : ∀ i j (h : i ≤ j), (t h).comp (f j) = f i)
    (hζ : ∀ i, IsZetaMap η ζ (σ i) (f i)) (α : ℕ → Ordinal.{v})
    (hd : ∀ i, HasLowerCentralDepth (f i) (α i)) :
    IsZetaMap η ζ (assemble t σ hσ) (assemble t f hf) ∧
      HasLowerCentralDepth (assemble t f hf) (⨆ i, α i) := by
  constructor
  · apply MonoidHom.ext
    intro x
    apply Subtype.ext
    funext i
    exact DFunLike.congr_fun (hζ i) x
  · intro x hx
    change assemble t f hf x = 1
    apply Subtype.ext
    funext i
    change f i x = 1
    exact (hd i).mono (Ordinal.le_iSup α i) hx

end SequentialGroupLimit
end HZFormalization
