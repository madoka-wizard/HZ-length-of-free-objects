import HZFormalization.InsertionIndices
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! # Subset indexing for repeated insertion -/

namespace HZFormalization

open scoped BigOperators

noncomputable section

/-- A choice of the inserted non-distinguished coordinates. -/
abbrev InsertionSubset (n d : ℕ) := {s : Finset (Fin (n + d)) // s.card = d}

private theorem insertionSubset_compl_card {n d : ℕ} (s : InsertionSubset n d) :
    (s.valᶜ : Finset (Fin (n + d))).card = n := by
  rw [Finset.card_compl, Fintype.card_fin, s.property, Nat.add_sub_cancel]

/-- The increasing embedding of the unchosen non-distinguished coordinates. -/
def insertionSubsetComplement {n d : ℕ} (s : InsertionSubset n d) : Fin n ↪ Fin (n + d) :=
  (s.valᶜ.orderEmbOfFin (insertionSubset_compl_card s)).toEmbedding

private theorem optionEmbedding_injective {I J : Type*} (f : I ↪ J) :
    Function.Injective (Option.map f) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (f.injective (Option.some.inj h))

/-- The manuscript's complement injection, also fixing the distinguished coordinate. -/
def insertionSubsetOmit {n d : ℕ} (s : InsertionSubset n d) :
    InsertionIndices n ↪ InsertionIndices (n + d) :=
  ⟨Option.map (insertionSubsetComplement s), optionEmbedding_injective _⟩

theorem insertionSubset_zero_val {n : ℕ} (s : InsertionSubset n 0) : s.val = ∅ :=
  Finset.card_eq_zero.mp s.property

theorem insertionSubsetOmit_zero {n : ℕ} (s : InsertionSubset n 0) :
    insertionSubsetOmit s = Function.Embedding.refl _ := by
  have h : insertionSubsetComplement s = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro j
    have h' := Finset.orderEmbOfFin_unique (insertionSubset_compl_card s)
      (f := id) (fun j => by simp [insertionSubset_zero_val s]) strictMono_id
    exact (congrFun h' j).symm
  apply Function.Embedding.ext
  rintro (_ | j)
  · rfl
  · exact congrArg some (DFunLike.congr_fun h j)

theorem not_mem_map_succAbove {k : ℕ} (i : Fin (k + 1)) (s : Finset (Fin k)) :
    i ∉ s.map i.succAboveEmb := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  exact Fin.succAbove_ne i j hj

/-- Insert one new chosen coordinate and transport the earlier choices to its complement. -/
def insertionSubsetExtend {n d : ℕ} (i : Fin (n + d + 1)) (s : InsertionSubset n d) :
    InsertionSubset n (d + 1) :=
  ⟨insert i (s.val.map i.succAboveEmb), by
    rw [Finset.card_insert_of_notMem (not_mem_map_succAbove i _), Finset.card_map, s.property]⟩

theorem insertionSubsetOmit_extend {n d : ℕ} (i : Fin (n + d + 1)) (s : InsertionSubset n d) :
    (insertionSubsetOmit s).trans (insertionOmit i) =
      insertionSubsetOmit (insertionSubsetExtend i s) := by
  have h : (insertionSubsetComplement s).trans i.succAboveEmb =
      insertionSubsetComplement (insertionSubsetExtend i s) := by
    apply Function.Embedding.ext
    intro j
    have h' := Finset.orderEmbOfFin_unique (insertionSubset_compl_card (insertionSubsetExtend i s))
      (f := i.succAbove ∘ insertionSubsetComplement s) (fun k => by
        apply Finset.mem_compl.mpr
        change i.succAbove (insertionSubsetComplement s k) ∉ insert i (s.val.map i.succAboveEmb)
        rw [Finset.mem_insert]
        rintro (hi | hk)
        · exact Fin.succAbove_ne _ _ hi
        · obtain ⟨l, hl, he⟩ := Finset.mem_map.mp hk
          have he' : l = insertionSubsetComplement s k := Fin.succAbove_right_injective he
          have hmem := Finset.orderEmbOfFin_mem s.valᶜ (insertionSubset_compl_card s) k
          exact (Finset.mem_compl.mp hmem) (he' ▸ hl)) ((Fin.strictMono_succAbove _).comp
          (s.valᶜ.orderEmbOfFin (insertionSubset_compl_card s)).strictMono)
    exact congrFun h' j
  apply Function.Embedding.ext
  rintro (_ | j)
  · rfl
  · exact congrArg some (DFunLike.congr_fun h j)

/-- Choosing the last inserted coordinate is equivalent to marking an element of the final subset. -/
def insertionSubsetIncidenceEquiv (n d : ℕ) :
    Fin (n + d + 1) × InsertionSubset n d ≃
      Σ s : InsertionSubset n (d + 1), {i // i ∈ s.val} :=
  (Equiv.ofBijective
    (fun is : Fin (n + d + 1) × InsertionSubset n d =>
      (⟨(insertionSubsetExtend is.1 is.2, is.1), Finset.mem_insert_self _ _⟩ :
        {si : InsertionSubset n (d + 1) × Fin (n + d + 1) // si.2 ∈ si.1.val})) (by
    constructor
    · rintro ⟨i, s⟩ ⟨j, t⟩ h
      have hi := congrArg (fun z => z.val.2) h
      change i = j at hi
      subst j
      have h' := congrArg (fun z => z.val.1.val.erase i) h
      change (insert i (s.val.map i.succAboveEmb)).erase i =
        (insert i (t.val.map i.succAboveEmb)).erase i at h'
      rw [Finset.erase_insert (not_mem_map_succAbove i _),
        Finset.erase_insert (not_mem_map_succAbove i _)] at h'
      exact Prod.ext rfl (Subtype.ext (Finset.map_injective i.succAboveEmb h'))
    · rintro ⟨⟨s, i⟩, hi⟩
      change i ∈ s.val at hi
      let T := (s.val.erase i).preimage i.succAbove (Fin.succAbove_right_injective (p := i)).injOn
      have hmap : T.map i.succAboveEmb = s.val.erase i := by
        ext j
        rw [Finset.mem_map]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact Finset.mem_preimage.mp hk
        · intro hj
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
          exact ⟨k, Finset.mem_preimage.mpr hj, rfl⟩
      have hcard : T.card = d := by
        rw [← Finset.card_map i.succAboveEmb, hmap, Finset.card_erase_of_mem hi, s.property]
        omega
      refine ⟨(i, ⟨T, hcard⟩), Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)⟩
      change insert i (T.map i.succAboveEmb) = s.val
      rw [hmap, Finset.insert_erase hi])).trans
    { toFun := fun z => ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
      invFun := fun z => ⟨(z.1, z.2.val), z.2.property⟩
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
      right_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl }

@[simp] theorem insertionSubsetIncidenceEquiv_fst {n d : ℕ} (i : Fin (n + d + 1))
    (s : InsertionSubset n d) :
    (insertionSubsetIncidenceEquiv n d (i, s)).1 = insertionSubsetExtend i s := rfl

theorem insertionSubset_sum_extend {A : Type*} [AddCommMonoid A] (n d : ℕ)
    (f : InsertionSubset n (d + 1) → A) :
    (∑ i : Fin (n + d + 1), ∑ s : InsertionSubset n d, f (insertionSubsetExtend i s)) =
      (d + 1) • ∑ s : InsertionSubset n (d + 1), f s := by
  classical
  rw [← Fintype.sum_prod_type']
  calc
    (∑ z : Fin (n + d + 1) × InsertionSubset n d, f (insertionSubsetExtend z.1 z.2)) =
        ∑ z : Σ s : InsertionSubset n (d + 1), {i // i ∈ s.val}, f z.1 :=
      Fintype.sum_equiv (insertionSubsetIncidenceEquiv n d) _ _ (by rintro ⟨i, s⟩; rfl)
    _ = ∑ s : InsertionSubset n (d + 1), ∑ _ : {i // i ∈ s.val}, f s := Fintype.sum_sigma _
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, s.property]

end
end HZFormalization