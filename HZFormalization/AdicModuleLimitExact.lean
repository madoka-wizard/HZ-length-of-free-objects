import HZFormalization.AdicModuleLimitMap

/-! # Exactness of adic module limits under an explicit Artin–Rees bound -/

namespace HZFormalization

section Cofinality
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {F E : ℕ → Submodule R M} {hF : Antitone F} {hE : Antitone E}

/-- A monotone reindexing into finer terms induces a linear comparison. -/
def moduleFiltrationLimitReindex (a : ℕ → ℕ) (ha : Monotone a) (hle : ∀ n, F (a n) ≤ E n) :
    moduleFiltrationLimit F hF →ₗ[R] moduleFiltrationLimit E hE where
  toFun x := ⟨fun n => Submodule.factor (hle n) (x.val (a n)), fun i j h => by
    dsimp only
    rw [← x.property (a i) (a j) (ha h), Submodule.factor_comp_apply, Submodule.factor_comp_apply]⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (Submodule.factor (hle n)) (x.val (a n)) (y.val (a n)))
  map_smul' r x := Subtype.ext (funext fun n => map_smul (Submodule.factor (hle n)) r (x.val (a n)))

private theorem moduleFiltrationLimitReindex_comp_cofinal
    (a b : ℕ → ℕ) (ha : Monotone a) (hb : Monotone b)
    (hab : ∀ i, F (a i) ≤ E i) (hba : ∀ i, E (b i) ≤ F i) (x : moduleFiltrationLimit F hF) :
    moduleFiltrationLimitReindex (hE := hF) (hF := hE) b hb hba
      (moduleFiltrationLimitReindex (hE := hE) (hF := hF) a ha hab x) = x := by
  apply Subtype.ext
  funext i
  let j := max i (a (b i))
  have hij : i ≤ j := le_max_left _ _
  have habj : a (b i) ≤ j := le_max_right _ _
  change Submodule.factor (hba i) (Submodule.factor (hab (b i)) (x.val (a (b i)))) = x.val i
  rw [Submodule.factor_comp_apply, ← x.property (a (b i)) j habj, ← x.property i j hij,
    Submodule.factor_comp_apply]

/-- Cofinal descending module filtrations have canonically linearly
equivalent limits. -/
def moduleFiltrationLimitCofinalEquiv
    (a b : ℕ → ℕ) (ha : Monotone a) (hb : Monotone b)
    (hab : ∀ i, F (a i) ≤ E i) (hba : ∀ i, E (b i) ≤ F i) :
    moduleFiltrationLimit F hF ≃ₗ[R] moduleFiltrationLimit E hE :=
  { moduleFiltrationLimitReindex a ha hab with
    invFun := moduleFiltrationLimitReindex b hb hba
    left_inv := moduleFiltrationLimitReindex_comp_cofinal (hE := hE) a b ha hb hab hba
    right_inv := moduleFiltrationLimitReindex_comp_cofinal (hE := hF) b a hb ha hba hab }

@[simp] theorem moduleFiltrationLimitCofinalEquiv_unit
    (a b : ℕ → ℕ) (ha : Monotone a) (hb : Monotone b)
    (hab : ∀ i, F (a i) ≤ E i) (hba : ∀ i, E (b i) ≤ F i) (x : M) :
    moduleFiltrationLimitCofinalEquiv (hF := hF) (hE := hE) a b ha hb hab hba
      (moduleFiltrationLimitUnit F hF x) = moduleFiltrationLimitUnit E hE x := rfl

end Cofinality

section Exact
variable {R L M N : Type*} [Ring R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {F : ℕ → Submodule R M} {E : ℕ → Submodule R N} {hF : Antitone F} {hE : Antitone E}

private theorem inclusionQuotient_injective (i : L →ₗ[R] M) (S : Submodule R M) :
    Function.Injective ((S.comap i).mapQ S i le_rfl) := by
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]

private theorem inclusionQuotient_exact (i : L →ₗ[R] M) (f : M →ₗ[R] N) (h : i.range = f.ker)
    (S : Submodule R M) (T : Submodule R N) (hf : S ≤ T.comap f) (hmap : S.map f = T)
    (x : M ⧸ S) (hx : S.mapQ T f hf x = 0) :
    ∃ y : L ⧸ S.comap i, (S.comap i).mapQ S i le_rfl y = x := by
  obtain ⟨a, rfl⟩ := S.mkQ_surjective x
  change T.mkQ (f a) = 0 at hx
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ, ← hmap] at hx
  obtain ⟨b, hb, hba⟩ := hx
  have hab : a - b ∈ i.range := by
    rw [h]
    change f (a - b) = 0
    rw [map_sub, hba, sub_self]
  obtain ⟨c, hc⟩ := hab
  refine ⟨(S.comap i).mkQ c, ?_⟩
  change S.mkQ (i c) = S.mkQ a
  rw [hc, map_sub, show S.mkQ b = 0 by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ], sub_zero]

/-- The map from the limit with the induced filtration on the source is
injective. -/
theorem moduleFiltrationLimitMap_induced_injective (i : L →ₗ[R] M) :
    Function.Injective (moduleFiltrationLimitMap (hF := fun _ _ h => Submodule.comap_mono (hF h))
      (hE := hF) i (fun _ => le_rfl : ∀ n, (F n).comap i ≤ (F n).comap i)) := by
  intro x y h
  apply Subtype.ext
  funext n
  exact inclusionQuotient_injective i (F n) (congrArg (fun z : moduleFiltrationLimit F hF => z.val n) h)

/-- A short exact sequence with the induced filtration on the kernel and the
image filtration on the quotient is exact on countable module limits. -/
theorem moduleFiltrationLimitMap_induced_exact (i : L →ₗ[R] M) (f : M →ₗ[R] N)
    (h : i.range = f.ker) (hf : ∀ n, F n ≤ (E n).comap f) (hmap : ∀ n, (F n).map f = E n) :
    (moduleFiltrationLimitMap (hF := fun _ _ hij => Submodule.comap_mono (hF hij))
      (hE := hF) i (fun _ => le_rfl : ∀ n, (F n).comap i ≤ (F n).comap i)).range =
      (moduleFiltrationLimitMap (hF := hF) (hE := hE) f hf).ker := by
  let S (n : ℕ) := (F n).comap i
  have hS : Antitone S := fun _ _ hij => Submodule.comap_mono (hF hij)
  let q (n : ℕ) := (S n).mapQ (F n) i le_rfl
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    apply Subtype.ext
    funext n
    obtain ⟨a, ha⟩ := (S n).mkQ_surjective (x.val n)
    change (F n).mapQ (E n) f (hf n) (q n (x.val n)) = 0
    rw [← ha]
    change (E n).mkQ (f (i a)) = 0
    have hia : i a ∈ f.ker := h ▸ ⟨a, rfl⟩
    rw [LinearMap.mem_ker.mp hia, map_zero]
  · intro x hx
    have hcoord (n : ℕ) : ∃ y : L ⧸ S n, q n y = x.val n :=
      inclusionQuotient_exact i f h (F n) (E n) (hf n) (hmap n) (x.val n)
        (congrArg (fun z : moduleFiltrationLimit E hE => z.val n)
          (show moduleFiltrationLimitMap (hF := hF) (hE := hE) f hf x = 0 from hx))
    choose y hy using hcoord
    have hycompat : ∀ a b (hab : a ≤ b), Submodule.factor (hS hab) (y b) = y a := by
      intro a b hab
      apply inclusionQuotient_injective i (F a)
      change q a (Submodule.factor (hS hab) (y b)) = q a (y a)
      rw [← moduleFiltrationQuotientMap_natural (hF := hS) (hE := hF) i
        (fun n => le_rfl : ∀ n, S n ≤ (F n).comap i) hab, hy, hy, x.property a b hab]
    exact ⟨⟨y, hycompat⟩, Subtype.ext (funext hy)⟩

variable (I : Ideal R)

/-- Pointwise cofinality of the induced and adic filtrations suffices for
adic completion of a short exact sequence to remain exact. -/
theorem adicModuleLimitMap_shortExact_of_cofinal
    (i : L →ₗ[R] M) (f : M →ₗ[R] N)
    (he : i.range = f.ker) (hf : Function.Surjective f)
    (hAR : ∀ n : ℕ, ∃ k : ℕ, (I ^ k • (⊤ : Submodule R M)).comap i ≤ I ^ n • ⊤) :
    Function.Injective (adicModuleLimitMap I i) ∧
      (adicModuleLimitMap I i).range = (adicModuleLimitMap I f).ker ∧
      Function.Surjective (adicModuleLimitMap I f) := by
  let F (n : ℕ) := I ^ n • (⊤ : Submodule R M)
  let E (n : ℕ) := I ^ n • (⊤ : Submodule R N)
  let A (n : ℕ) := I ^ n • (⊤ : Submodule R L)
  let S (n : ℕ) := (F n).comap i
  have hF : Antitone F := fun _ _ h => Submodule.pow_smul_top_le I M h
  have hA : Antitone A := fun _ _ h => Submodule.pow_smul_top_le I L h
  have hS : Antitone S := fun _ _ h => Submodule.comap_mono (hF h)
  have hAS (n : ℕ) : A n ≤ S n := by
    apply Submodule.map_le_iff_le_comap.mp
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  choose a ha using hAR
  let b (n : ℕ) := (Finset.range (n + 1)).sup a
  have hb : Monotone b := fun _ _ h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
  have hbA (n : ℕ) : S (b n) ≤ A n :=
    (hS (Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_self n)))).trans (ha n)
  let e := moduleFiltrationLimitCofinalEquiv (hF := hA) (hE := hS) id b monotone_id hb hAS hbA
  let j := moduleFiltrationLimitMap (hF := hS) (hE := hF) i
    (fun n => le_rfl : ∀ n, S n ≤ (F n).comap i)
  have heq : adicModuleLimitMap I i = j.comp e.toLinearMap := by
    ext x n
    obtain ⟨a, ha⟩ := (A n).mkQ_surjective (x.val n)
    change (A n).mapQ (F n) i (hAS n) (x.val n) =
      (S n).mapQ (F n) i le_rfl (Submodule.factor (hAS n) (x.val n))
    rw [← ha]
    rfl
  have hmap (n : ℕ) : (F n).map f = E n := by
    change (I ^ n • (⊤ : Submodule R M)).map f = _
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  have hFE (n : ℕ) : F n ≤ (E n).comap f :=
    Submodule.map_le_iff_le_comap.mp (hmap n).le
  refine ⟨?_, ?_, adicModuleLimitMap_surjective I f hf⟩
  · rw [heq]
    exact (moduleFiltrationLimitMap_induced_injective (hF := hF) i).comp e.injective
  · rw [heq, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact moduleFiltrationLimitMap_induced_exact (hF := hF) i f he hFE hmap

/-- A uniform Artin–Rees containment also suffices for exactness. -/
theorem adicModuleLimitMap_shortExact_of_artinRees
    (i : L →ₗ[R] M) (f : M →ₗ[R] N)
    (he : i.range = f.ker) (hf : Function.Surjective f)
    (k : ℕ) (hAR : ∀ n, (I ^ (k + n) • (⊤ : Submodule R M)).comap i ≤ I ^ n • ⊤) :
    Function.Injective (adicModuleLimitMap I i) ∧
      (adicModuleLimitMap I i).range = (adicModuleLimitMap I f).ker ∧
      Function.Surjective (adicModuleLimitMap I f) :=
  adicModuleLimitMap_shortExact_of_cofinal I i f he hf fun n => ⟨k + n, hAR n⟩

end Exact

end HZFormalization
