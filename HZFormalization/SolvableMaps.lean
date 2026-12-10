import Mathlib.GroupTheory.Solvable

namespace HZFormalization

/-- A homomorphism surjective on abelianizations detects a trivial map to an abelian group. -/
theorem eq_one_of_abelianization_surjective {G H A : Type*} [Group G] [Group H] [CommGroup A]
    (f : G →* H) (hf : Function.Surjective (Abelianization.map f))
    (g : H →* A) (hg : g.comp f = 1) : g = 1 := by
  apply Abelianization.lift.injective
  apply MonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  have hsurj : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  obtain ⟨a, rfl⟩ := hsurj x
  rw [Abelianization.map_of, Abelianization.lift_apply_of, Abelianization.lift_apply_of]
  exact DFunLike.congr_fun hg a

/-- A map to a solvable group is trivial if it kills a map that is surjective on abelianizations.
This gives the group-theoretic step of Lemma 6.4(2) when `f` is the completion map. -/
theorem eq_one_of_abelianization_surjective_of_solvable {G H S : Type*}
    [Group G] [Group H] [Group S] [IsSolvable S]
    (f : G →* H) (hf : Function.Surjective (Abelianization.map f))
    (g : H →* S) (hg : g.comp f = 1) : g = 1 := by
  have hgRange : g.rangeRestrict.comp f = 1 := by
    apply MonoidHom.ext
    intro a
    exact Subtype.ext (DFunLike.congr_fun hg a)
  have hab : Abelianization.of.comp g.rangeRestrict = 1 :=
    eq_one_of_abelianization_surjective f hf _ (by
      rw [MonoidHom.comp_assoc, hgRange]
      ext
      simp)
  have hperfect : commutator g.range = ⊤ := by
    apply top_unique
    intro r _
    obtain ⟨x, rfl⟩ := g.rangeRestrict_surjective r
    rw [← Abelianization.ker_of g.range, MonoidHom.mem_ker]
    exact DFunLike.congr_fun hab x
  have : Subsingleton g.range := by
    by_contra h
    letI := not_subsingleton_iff_nontrivial.mp h
    exact (ne_of_lt (IsSolvable.commutator_lt_top_of_nontrivial g.range)) hperfect
  apply MonoidHom.ext
  intro x
  exact congrArg Subtype.val (Subsingleton.elim (g.rangeRestrict x) 1)

end HZFormalization
