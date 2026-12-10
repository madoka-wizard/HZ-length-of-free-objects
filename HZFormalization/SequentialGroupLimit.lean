import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Exactness for sequential inverse limits of groups -/

universe u v

namespace HZFormalization.SequentialGroupLimit

variable {A : ℕ → Type u} {B : ℕ → Type v} [∀ i, Group (A i)] [∀ i, Group (B i)]

/-- The transition maps of an inverse sequence. -/
abbrev Transition (A : ℕ → Type*) [∀ i, Group (A i)] := ∀ ⦃i j : ℕ⦄, i ≤ j → A j →* A i

variable (a : Transition A) (b : Transition B)

/-- The subgroup of compatible tuples. -/
def subgroup (a : Transition A) : Subgroup (∀ i, A i) where
  carrier := {x | ∀ i j (h : i ≤ j), a h (x j) = x i}
  one_mem' := fun _ _ _ => map_one _
  mul_mem' := by
    intro x y hx hy i j h
    change a h (x j * y j) = x i * y i
    rw [map_mul, hx i j h, hy i j h]
  inv_mem' := by
    intro x hx i j h
    change a h (x j)⁻¹ = (x i)⁻¹
    rw [map_inv, hx i j h]

abbrev Limit (a : Transition A) := subgroup a

/-- The coordinate projection from the inverse limit. -/
def proj (i : ℕ) : Limit a →* A i where
  toFun x := x.val i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem compatible (x : Limit a) {i j : ℕ} (h : i ≤ j) : a h (proj a j x) = proj a i x :=
  x.property i j h

variable (f : ∀ i, A i →* B i)
  (hf : ∀ i j (h : i ≤ j) (x : A j), b h (f j x) = f i (a h x))

/-- The homomorphism of inverse limits induced by commuting stage maps. -/
def map : Limit a →* Limit b where
  toFun x := ⟨fun i => f i (x.val i), fun i j h => (hf i j h _).trans (congrArg (f i) (x.property i j h))⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

@[simp] theorem proj_map (i : ℕ) (x : Limit a) : proj b i (map a b f hf x) = f i (proj a i x) := rfl

theorem map_bijective_of_stage (hbij : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (map a b f hf) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext i
    exact (hbij i).1 (congrArg (fun z : Limit b => z.val i) hxy)
  · intro y
    choose x hx using fun i => (hbij i).2 (y.val i)
    refine ⟨⟨x, ?_⟩, Subtype.ext (funext hx)⟩
    intro i j h
    apply (hbij i).1
    rw [← hf i j h, hx j, hx i, y.property i j h]

/-- Restriction of transition maps to the kernels of a commuting family. -/
def kernelTransition : Transition (fun i => (f i).ker) :=
  fun i j h => ((a h).comp (f j).ker.subtype).codRestrict _ fun x => by
    change f i (a h x.val) = 1
    rw [← hf i j h, show f j x.val = 1 from x.property, map_one]

/-- The kernel of the comparison of inverse limits is the inverse limit
of the kernels. -/
def kernelEquiv : (map a b f hf).ker ≃* Limit (kernelTransition a b f hf) where
  toFun x :=
    ⟨fun i => ⟨x.val.val i, congrArg (fun z : Limit b => z.val i) x.property⟩,
      fun i j h => Subtype.ext (x.val.property i j h)⟩
  invFun x :=
    ⟨⟨fun i => (x.val i).val, fun i j h => congrArg Subtype.val (x.property i j h)⟩,
      Subtype.ext (funext fun i => (x.val i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Compatible lifts can be built recursively when every stage map and
every transition on its kernel is surjective. -/
theorem map_surjective_of_kernelTransition
    (haId : ∀ i (x : A i), a (le_refl i) x = x)
    (haComp : ∀ i j k (h : i ≤ j) (h' : j ≤ k) (x : A k), a h (a h' x) = a (h.trans h') x)
    (hsurj : ∀ i, Function.Surjective (f i))
    (hker : ∀ i, Function.Surjective (kernelTransition a b f hf (Nat.le_succ i))) :
    Function.Surjective (map a b f hf) := by
  intro y
  let Fiber (i : ℕ) := {x : A i // f i x = y.val i}
  obtain ⟨x₀, hx₀⟩ := hsurj 0 (y.val 0)
  have hstep (i : ℕ) (x : Fiber i) :
      ∃ x' : Fiber (i + 1), a (Nat.le_succ i) x'.val = x.val := by
    obtain ⟨z, hz⟩ := hsurj (i + 1) (y.val (i + 1))
    let d := (a (Nat.le_succ i) z)⁻¹ * x.val
    have hd : d ∈ (f i).ker := by
      change f i ((a (Nat.le_succ i) z)⁻¹ * x.val) = 1
      rw [map_mul, map_inv, ← hf i (i + 1) (Nat.le_succ i), hz,
        y.property i (i + 1) (Nat.le_succ i), x.property, inv_mul_cancel]
    obtain ⟨w, hw⟩ := hker i ⟨d, hd⟩
    have hw' : a (Nat.le_succ i) w.val = d := congrArg Subtype.val hw
    have hw1 : f (i + 1) w.val = 1 := w.property
    refine ⟨⟨z * w.val, by rw [map_mul, hz, hw1, mul_one]⟩, ?_⟩
    rw [map_mul, hw']
    exact mul_inv_cancel_left _ _
  let s : ∀ i, Fiber i := Nat.rec ⟨x₀, hx₀⟩ fun i x => (hstep i x).choose
  have hs (i : ℕ) : a (Nat.le_succ i) (s (i + 1)).val = (s i).val :=
    (hstep i (s i)).choose_spec
  have hcompat (i j : ℕ) (h : i ≤ j) : a h (s j).val = (s i).val := by
    induction h with
    | refl => exact haId _ _
    | @step j h ih =>
      rw [← haComp i j (j + 1) h (Nat.le_succ j), hs, ih]
  exact ⟨⟨fun i => (s i).val, hcompat⟩, Subtype.ext (funext fun i => (s i).property)⟩

end HZFormalization.SequentialGroupLimit
