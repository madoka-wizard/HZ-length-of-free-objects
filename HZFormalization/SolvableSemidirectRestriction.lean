import HZFormalization.SolvableMaps
import Mathlib.GroupTheory.SemidirectProduct

/-! # Restricting a semidirect product over a solvable quotient -/

namespace HZFormalization

variable {G H M N B : Type*} [Group G] [Group H] [Group M] [Group N] [Group B]

/-- Include the semidirect product over the first factor of the acting group. -/
def semidirectOverInl (α : B →* MulAut N) (β : (N ⋊[α] B) →* MulAut M) :
    M ⋊[β.comp SemidirectProduct.inl] N →* M ⋊[β] (N ⋊[α] B) :=
  SemidirectProduct.map (MonoidHom.id M) SemidirectProduct.inl (by
    intro n
    ext m
    rfl)

theorem semidirectOverInl_injective (α : B →* MulAut N) (β : (N ⋊[α] B) →* MulAut M) :
    Function.Injective (semidirectOverInl α β) := by
  intro x y h
  apply SemidirectProduct.ext
  · exact congrArg (fun g : M ⋊[β] (N ⋊[α] B) => g.left) h
  · exact congrArg (fun g : M ⋊[β] (N ⋊[α] B) => g.right.left) h

/-- If the projection to the solvable factor kills an abelianization-surjective map, the
homomorphism factors through the semidirect product over the remaining factor. This is the
restriction step in Lemma 6.22. -/
theorem existsUnique_semidirect_restriction_of_solvable [IsSolvable B]
    (α : B →* MulAut N) (β : (N ⋊[α] B) →* MulAut M)
    (f : G →* H) (hf : Function.Surjective (Abelianization.map f))
    (g : H →* M ⋊[β] (N ⋊[α] B))
    (hkill : ∀ x, (g (f x)).right.right = 1) :
    ∃! l : H →* M ⋊[β.comp SemidirectProduct.inl] N, (semidirectOverInl α β).comp l = g := by
  let p : H →* B := SemidirectProduct.rightHom.comp (SemidirectProduct.rightHom.comp g)
  have hp : p = 1 := eq_one_of_abelianization_surjective_of_solvable f hf p (MonoidHom.ext hkill)
  have hright (x : H) : SemidirectProduct.inl (g x).right.left = (g x).right := by
    exact SemidirectProduct.ext rfl (DFunLike.congr_fun hp x).symm
  let value (x : H) : M ⋊[β.comp SemidirectProduct.inl] N := ⟨(g x).left, (g x).right.left⟩
  have hvalue (x : H) : semidirectOverInl α β (value x) = g x :=
    SemidirectProduct.ext rfl (hright x)
  let l : H →* M ⋊[β.comp SemidirectProduct.inl] N :=
    { toFun := value
      map_one' := (semidirectOverInl_injective α β) (by simp only [hvalue, map_one])
      map_mul' := fun x y => (semidirectOverInl_injective α β) (by
        simp only [hvalue, map_mul]) }
  refine ⟨l, MonoidHom.ext hvalue, fun l' hl' => ?_⟩
  exact MonoidHom.ext fun x => (semidirectOverInl_injective α β)
    ((DFunLike.congr_fun hl' x).trans (hvalue x).symm)

end HZFormalization
