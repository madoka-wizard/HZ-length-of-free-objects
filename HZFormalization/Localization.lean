import HZFormalization.IntegralHomology
import HZFormalization.LowerCentral

/-!
# Integral homological locality

This file defines the homological class of maps and the universal property of
localization. The universal-property lemmas apply to an explicitly supplied
localization unit.
-/

universe u

namespace HZFormalization

variable {G H K L : Type u} [Group G] [Group H] [Group K] [Group L]

/-- An HZ-map is an isomorphism on first integral homology and an epimorphism on second. -/
def IsHZMap (f : G →* H) : Prop :=
  Function.Bijective (integralHomologyMap f 1) ∧
    Function.Surjective (integralHomologyMap f 2)

theorem isHZMap_iff_abelianization (f : G →* H) :
    IsHZMap f ↔ Function.Bijective (Abelianization.map f) ∧
      Function.Surjective (integralHomologyMap f 2) := by
  rw [IsHZMap, integralHomologyMap_one_bijective_iff]

theorem IsHZMap.comp {f : G →* H} {g : H →* K} (hg : IsHZMap g) (hf : IsHZMap f) :
    IsHZMap (g.comp f) := by
  unfold IsHZMap
  rw [integralHomologyMap_comp, integralHomologyMap_comp]
  exact ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- Cancellation of an HZ-map from the source end of a composite. -/
theorem IsHZMap.of_comp {f : G →* H} {g : H →* K} (hgf : IsHZMap (g.comp f))
    (hf : IsHZMap f) : IsHZMap g := by
  obtain ⟨h₁, h₂⟩ := hgf
  rw [integralHomologyMap_comp] at h₁ h₂
  refine ⟨⟨?_, Function.Surjective.of_comp h₁.2⟩, Function.Surjective.of_comp h₂⟩
  intro x y hxy
  obtain ⟨x', rfl⟩ := hf.1.2 x
  obtain ⟨y', rfl⟩ := hf.1.2 y
  exact congrArg (integralHomologyMap f 1) (h₁.1 hxy)

/-- HZ-locality is the unique extension property against HZ-maps. -/
def IsHZLocal (K : Type u) [Group K] : Prop :=
  ∀ {G H : Type u} [Group G] [Group H] (f : G →* H), IsHZMap f →
    Function.Bijective (fun g : H →* K => g.comp f)

/-- Products of local groups are local. -/
theorem isHZLocal_pi {ι : Type u} (A : ι → Type u) [∀ i, Group (A i)]
    (hA : ∀ i, IsHZLocal (A i)) : IsHZLocal (∀ i, A i) := by
  intro G H _ _ f hf
  constructor
  · intro g g' h
    apply MonoidHom.ext
    intro y
    funext i
    have hi := congrArg ((Pi.evalMonoidHom A i).comp) h
    rw [← MonoidHom.comp_assoc, ← MonoidHom.comp_assoc] at hi
    exact DFunLike.congr_fun ((hA i f hf).1 hi) y
  · intro g
    choose lift hlift using fun i => (hA i f hf).2 ((Pi.evalMonoidHom A i).comp g)
    refine ⟨Pi.monoidHom lift, MonoidHom.ext fun x => funext fun i => ?_⟩
    exact DFunLike.congr_fun (hlift i) x

/-- Equalizers of maps between local groups are local. -/
theorem IsHZLocal.eqLocus (hK : IsHZLocal K) (hL : IsHZLocal L) (p q : K →* L) :
    IsHZLocal (p.eqLocus q) := by
  intro G H _ _ f hf
  constructor
  · intro g g' h
    have h' := congrArg ((p.eqLocus q).subtype.comp) h
    rw [← MonoidHom.comp_assoc, ← MonoidHom.comp_assoc] at h'
    exact MonoidHom.ext fun y => Subtype.ext (DFunLike.congr_fun ((hK f hf).1 h') y)
  · intro g
    obtain ⟨φ, hφ⟩ := (hK f hf).2 ((p.eqLocus q).subtype.comp g)
    change φ.comp f = _ at hφ
    have heq : p.comp φ = q.comp φ := by
      apply (hL f hf).1
      change (p.comp φ).comp f = (q.comp φ).comp f
      rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, hφ]
      exact MonoidHom.ext fun x => (g x).property
    refine ⟨φ.codRestrict _ (fun x => DFunLike.congr_fun heq x), ?_⟩
    exact MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun hφ x)

/-- Kernels of maps between local groups are local. -/
theorem IsHZLocal.ker (hK : IsHZLocal K) (hL : IsHZLocal L) (p : K →* L) : IsHZLocal p.ker := by
  have h : p.eqLocus (1 : K →* L) = p.ker := by
    ext x
    rfl
  rw [← h]
  intro G H _ _ f hf
  exact IsHZLocal.eqLocus hK hL p (1 : K →* L) f hf

/-- A localization unit is an HZ-map into a local group. -/
structure IsHZLocalization (η : G →* L) : Prop where
  hzMap : IsHZMap η
  localTarget : IsHZLocal L

namespace IsHZLocalization

variable {η : G →* L} (hη : IsHZLocalization η)

include hη

/-- Extension of a map from the source to any local group. -/
noncomputable def lift (hK : IsHZLocal K) (f : G →* K) : L →* K :=
  Classical.choose ((hK η hη.hzMap).2 f)

@[simp] theorem lift_comp (hK : IsHZLocal K) (f : G →* K) :
    (hη.lift hK f).comp η = f :=
  Classical.choose_spec ((hK η hη.hzMap).2 f)

theorem hom_ext (hK : IsHZLocal K) {f g : L →* K} (h : f.comp η = g.comp η) : f = g :=
  (hK η hη.hzMap).1 h

theorem existsUnique_lift (hK : IsHZLocal K) (f : G →* K) :
    ∃! g : L →* K, g.comp η = f :=
  ⟨hη.lift hK f, hη.lift_comp hK f, fun _ hg =>
    hη.hom_ext hK (hg.trans (hη.lift_comp hK f).symm)⟩

/-- Embedding the source into a local group makes its localization unit injective. -/
theorem unit_injective_of_local_embedding (hK : IsHZLocal K) (f : G →* K)
    (hf : Function.Injective f) : Function.Injective η := by
  intro x y hxy
  apply hf
  have hcomp := hη.lift_comp hK f
  rw [← hcomp]
  exact congrArg (hη.lift hK f) hxy

/-- The final detection argument of Theorem D, for any source embedded in a local group. -/
theorem lt_length_of_local_embedding (hK : IsHZLocal K) (f : G →* K)
    (hf : Function.Injective f) (hL : TransfinitelyNilpotent L)
    {α : Ordinal.{u}} {x : G} (hx : x ∈ lowerCentral G α) (hx1 : x ≠ 1) :
    α < transfiniteNilpotencyLength hL := by
  apply lt_transfiniteNilpotencyLength hL
  intro hbot
  have hx' := lowerCentral_mem_map η hx
  rw [hbot, Subgroup.mem_bot, ← map_one η] at hx'
  exact hx1 (hη.unit_injective_of_local_embedding hK f hf hx')

/-- The comparison between two localizations of the same group. -/
noncomputable def equiv {κ : G →* K} (hκ : IsHZLocalization κ) : L ≃* K := by
  let f := hη.lift hκ.localTarget κ
  let g := hκ.lift hη.localTarget η
  have hgf : g.comp f = MonoidHom.id L := by
    apply hη.hom_ext hη.localTarget
    rw [MonoidHom.comp_assoc]
    simp [f, g]
  have hfg : f.comp g = MonoidHom.id K := by
    apply hκ.hom_ext hκ.localTarget
    rw [MonoidHom.comp_assoc]
    simp [f, g]
  have hleft : Function.LeftInverse g f := fun x => DFunLike.congr_fun hgf x
  have hright : Function.RightInverse g f := fun x => DFunLike.congr_fun hfg x
  exact MulEquiv.ofBijective f ⟨hleft.injective, hright.surjective⟩

@[simp] theorem equiv_comp {κ : G →* K} (hκ : IsHZLocalization κ) :
    (hη.equiv hκ).toMonoidHom.comp η = κ :=
  hη.lift_comp hκ.localTarget κ

end IsHZLocalization

end HZFormalization
