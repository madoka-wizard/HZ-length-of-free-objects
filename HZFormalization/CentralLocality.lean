import HZFormalization.FiveTerm
import HZFormalization.SolvableMaps
import Mathlib.GroupTheory.Nilpotent

/-!
# Closure of integral homological locality under central extensions

A central extension pulled back along a map from the target of an HZ-map
splits if the source map lifts. The five-term sequence detects injectivity
of the central kernel in the abelianization. The first homology isomorphism
then determines a complement containing the given lift.
-/

universe u

namespace HZFormalization

variable {G H P E B : Type u} [Group G] [Group H] [Group P] [Group E] [Group B]

private theorem abelianization_ker_preimage (p : P →* H) (hp : Function.Surjective p)
    (y : Abelianization P) (hy : Abelianization.map p y = 1) :
    ∃ x ∈ p.ker, Abelianization.of x = y := by
  obtain ⟨a, rfl⟩ := (show Function.Surjective (Abelianization.of : P →* Abelianization P) from
    QuotientGroup.mk'_surjective (commutator P)) y
  have ha : p a ∈ commutator H := by
    rwa [← Abelianization.ker_of, MonoidHom.mem_ker, ← Abelianization.map_of]
  have heq : (commutator P).map p = commutator H := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hp, ← commutator_def]
  obtain ⟨b, hb, hab⟩ := heq.symm ▸ ha
  have hb' : Abelianization.of b = 1 := by
    rwa [← MonoidHom.mem_ker, Abelianization.ker_of]
  refine ⟨a * b⁻¹, MonoidHom.mem_ker.mpr ?_, ?_⟩
  · rw [map_mul, map_inv, hab, mul_inv_cancel]
  · rw [map_mul, map_inv, hb', inv_one, mul_one]

/-- If a surjective map has kernel embedded in the abelianization of its
source, a lift of an abelianization equivalence extends to a section. -/
theorem exists_section_of_injective_abelianization_ker (p : P →* H) (hp : Function.Surjective p)
    (hker : ∀ x ∈ p.ker, Abelianization.of x = 1 → x = 1)
    (f : G →* H) (hf : Function.Bijective (Abelianization.map f))
    (j : G →* P) (hj : p.comp j = f) :
    ∃ l : H →* P, l.comp f = j ∧ p.comp l = MonoidHom.id H := by
  let e := MulEquiv.ofBijective (Abelianization.map f) hf
  let s := (Abelianization.map j).comp e.symm.toMonoidHom
  have hs (y : Abelianization H) : Abelianization.map p (s y) = y := by
    change Abelianization.map p (Abelianization.map j (e.symm y)) = y
    rw [Abelianization.map_map_apply, hj]
    exact e.apply_symm_apply y
  let S := (Abelianization.of : P →* Abelianization P).eqLocus
    (s.comp ((Abelianization.of : H →* Abelianization H).comp p))
  have hjS (x : G) : j x ∈ S := by
    change Abelianization.of (j x) = s (Abelianization.of (p (j x)))
    rw [show p (j x) = f x from DFunLike.congr_fun hj x, ← Abelianization.map_of f,
      ← Abelianization.map_of j]
    change Abelianization.map j (Abelianization.of x) = Abelianization.map j (e.symm (e (Abelianization.of x)))
    rw [e.symm_apply_apply]
  let q := p.comp S.subtype
  have hq_inj : Function.Injective q := by
    apply (injective_iff_map_eq_one q).mpr
    intro x hx
    change p x.val = 1 at hx
    apply Subtype.ext
    apply hker x.val (MonoidHom.mem_ker.mpr hx)
    have h : Abelianization.of x.val = s (Abelianization.of (p x.val)) := x.property
    rw [h, hx, map_one, map_one]
  have hq_surj : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := hp y
    let d := (s (Abelianization.of y))⁻¹ * Abelianization.of x
    have hd : Abelianization.map p d = 1 := by
      change Abelianization.map p ((s (Abelianization.of y))⁻¹ * Abelianization.of x) = 1
      rw [map_mul, map_inv, hs, Abelianization.map_of, hx, inv_mul_cancel]
    obtain ⟨n, hn, hn'⟩ := abelianization_ker_preimage p hp d hd
    have hpn : p (x * n⁻¹) = y := by
      rw [map_mul, map_inv, hx, MonoidHom.mem_ker.mp hn, inv_one, mul_one]
    refine ⟨⟨x * n⁻¹, ?_⟩, hpn⟩
    change Abelianization.of (x * n⁻¹) = s (Abelianization.of (p (x * n⁻¹)))
    rw [hpn, map_mul, map_inv, hn']
    change Abelianization.of x * ((s (Abelianization.of y))⁻¹ * Abelianization.of x)⁻¹ =
      s (Abelianization.of y)
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  let i := MulEquiv.ofBijective q ⟨hq_inj, hq_surj⟩
  refine ⟨S.subtype.comp i.symm.toMonoidHom, ?_, ?_⟩
  · apply MonoidHom.ext
    intro x
    have h : i.symm (f x) = (⟨j x, hjS x⟩ : S) := by
      apply i.injective
      rw [i.apply_symm_apply]
      exact (DFunLike.congr_fun hj x).symm
    exact congrArg Subtype.val h
  · exact MonoidHom.ext fun x => i.apply_symm_apply x

/-- A lift of an HZ-map through a central extension of its target extends to
a section of that extension. -/
theorem exists_section_of_HZMap_central_ker (p : P →* H) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center P) (f : G →* H) (hf : IsHZMap f)
    (j : G →* P) (hj : p.comp j = f) :
    ∃ l : H →* P, l.comp f = j ∧ p.comp l = MonoidHom.id H := by
  apply exists_section_of_injective_abelianization_ker p hp _ f ((isHZMap_iff_abelianization f).mp hf).1 j hj
  intro x hx hab
  let n : p.ker := ⟨x, hx⟩
  let z := Additive.ofMul (RelativeAbelianization.of p.ker n)
  have hz : relativeAbelianizationToHomology p z = 0 := by
    apply (integralH1EquivAbelianization P).injective
    change integralH1EquivAbelianization P
      (relativeAbelianizationToHomology p (Additive.ofMul (RelativeAbelianization.of p.ker n))) = _
    rw [relativeAbelianizationToHomology_of, map_zero]
    exact congrArg Additive.ofMul hab
  obtain ⟨y, hy⟩ := (exact_transgression_relativeAbelianizationToHomology p hp z).mp hz
  obtain ⟨w, hw⟩ := hf.2 y
  have hcomp : integralHomologyMap (p.comp j) 2 w =
      integralHomologyMap p 2 (integralHomologyMap j 2 w) := by
    rw [integralHomologyMap_comp, ModuleCat.comp_apply]
  rw [hj] at hcomp
  have hsurj : integralHomologyMap p 2 (integralHomologyMap j 2 w) = y := hcomp.symm.trans hw
  have hz₀ : z = 0 := by
    rw [← hy, ← hsurj]
    exact (exact_integralHomologyMap_transgression p hp).apply_apply_eq_zero _
  have hn : RelativeAbelianization.of p.ker n = 1 := hz₀
  have hmem := (QuotientGroup.eq_one_iff n).mp hn
  change x ∈ ⁅p.ker, (⊤ : Subgroup P)⁆ at hmem
  have hbot : ⁅p.ker, (⊤ : Subgroup P)⁆ ≤ ⊥ := by
    apply Subgroup.commutator_le.mpr
    intro a ha b _
    exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      ((Subgroup.mem_center_iff.mp (hc ha)) b).symm)
  exact hbot hmem

/-- Two lifts through a central kernel agree if they agree after a map that
is surjective on abelianizations. -/
theorem eq_of_abelianization_surjective_of_central_ker (p : E →* B)
    (hc : p.ker ≤ Subgroup.center E) (f : G →* H)
    (hf : Function.Surjective (Abelianization.map f)) {g h : H →* E}
    (hproj : p.comp g = p.comp h) (hres : g.comp f = h.comp f) : g = h := by
  have hd (x : H) : g x * (h x)⁻¹ ∈ Subgroup.center E := by
    apply hc
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv]
    exact mul_inv_eq_one.mpr (DFunLike.congr_fun hproj x)
  let d : H →* Subgroup.center E :=
    { toFun := fun x => ⟨g x * (h x)⁻¹, hd x⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro x y
        apply Subtype.ext
        change g (x * y) * (h (x * y))⁻¹ = (g x * (h x)⁻¹) * (g y * (h y)⁻¹)
        rw [map_mul, map_mul, mul_inv_rev]
        calc
          (g x * g y) * ((h y)⁻¹ * (h x)⁻¹) = g x * ((g y * (h y)⁻¹) * (h x)⁻¹) := by
            simp only [mul_assoc]
          _ = g x * ((h x)⁻¹ * (g y * (h y)⁻¹)) := by
            rw [(Subgroup.mem_center_iff.mp (hd y) ((h x)⁻¹)).symm]
          _ = (g x * (h x)⁻¹) * (g y * (h y)⁻¹) := by rw [mul_assoc] }
  have hdcomp : d.comp f = 1 := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    change g (f x) * (h (f x))⁻¹ = 1
    exact mul_inv_eq_one.mpr (DFunLike.congr_fun hres x)
  have hd₁ := eq_one_of_abelianization_surjective f hf d hdcomp
  apply MonoidHom.ext
  intro x
  exact mul_inv_eq_one.mp (congrArg Subtype.val (DFunLike.congr_fun hd₁ x))

/-- Central extensions have the unique lifting property against HZ-maps. -/
theorem existsUnique_lift_of_HZMap_central_ker (p : E →* B)
    (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center E) (f : G →* H) (hf : IsHZMap f)
    (q : H →* B) (g : G →* E) (hcomp : p.comp g = q.comp f) :
    ∃! l : H →* E, l.comp f = g ∧ p.comp l = q := by
  let F := (p.comp (MonoidHom.fst E H)).eqLocus (q.comp (MonoidHom.snd E H))
  let left := (MonoidHom.fst E H).comp F.subtype
  let right := (MonoidHom.snd E H).comp F.subtype
  have hright : Function.Surjective right := by
    intro y
    obtain ⟨x, hx⟩ := hp (q y)
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  have hcenter : right.ker ≤ Subgroup.center F := by
    intro x hx
    have hxr : x.val.2 = 1 := hx
    have hxl : x.val.1 ∈ p.ker := by
      have heq : p x.val.1 = q x.val.2 := x.property
      rw [hxr, map_one] at heq
      exact MonoidHom.mem_ker.mpr heq
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    exact Prod.ext ((Subgroup.mem_center_iff.mp (hc hxl)) y.val.1) (by
      change y.val.2 * x.val.2 = x.val.2 * y.val.2
      rw [hxr, mul_one, one_mul])
  let j := (g.prod f).codRestrict F (fun x => DFunLike.congr_fun hcomp x)
  have hj : right.comp j = f := rfl
  obtain ⟨l, hl, hproj⟩ := exists_section_of_HZMap_central_ker right hright hcenter f hf j hj
  let lift := left.comp l
  have hlift : lift.comp f = g := by
    change (left.comp l).comp f = g
    rw [MonoidHom.comp_assoc, hl]
    rfl
  have hp_lift : p.comp lift = q := by
    apply MonoidHom.ext
    intro x
    have heq : p (left (l x)) = q (right (l x)) := (l x).property
    change p (left (l x)) = q x
    rw [heq, show right (l x) = x from DFunLike.congr_fun hproj x]
  refine ⟨lift, ⟨hlift, hp_lift⟩, ?_⟩
  intro l' hl'
  exact eq_of_abelianization_surjective_of_central_ker p hc f
    ((isHZMap_iff_abelianization f).mp hf).1.2 (hl'.2.trans hp_lift.symm) (hl'.1.trans hlift.symm)

/-- The central-extension assertion of (L1). -/
theorem IsHZLocal.of_central_extension (hB : IsHZLocal B) (p : E →* B)
    (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center E) : IsHZLocal E := by
  intro G H _ _ f hf
  constructor
  · intro g h hres
    change g.comp f = h.comp f at hres
    have hproj : p.comp g = p.comp h := by
      apply (hB f hf).1
      change (p.comp g).comp f = (p.comp h).comp f
      rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, hres]
    exact eq_of_abelianization_surjective_of_central_ker p hc f
      ((isHZMap_iff_abelianization f).mp hf).1.2 hproj hres
  · intro g
    obtain ⟨q, hq⟩ := (hB f hf).2 (p.comp g)
    obtain ⟨l, hl, _⟩ := existsUnique_lift_of_HZMap_central_ker p hp hc f hf q g hq.symm
    exact ⟨l, hl.1⟩

/-- Trivial groups are HZ-local. -/
theorem isHZLocal_of_subsingleton (K : Type u) [Group K] [Subsingleton K] : IsHZLocal K := by
  intro G H _ _ f _
  exact ⟨fun g h _ => MonoidHom.ext fun _ => Subsingleton.elim _ _,
    fun g => ⟨1, MonoidHom.ext fun _ => Subsingleton.elim _ _⟩⟩

/-- Nilpotent groups are HZ-local, by induction through central quotients. -/
theorem isHZLocal_of_isNilpotent (K : Type u) [Group K] [Group.IsNilpotent K] : IsHZLocal K := by
  refine nilpotent_center_quotient_ind (P := fun K _ _ => IsHZLocal K) K
    (fun K _ _ => isHZLocal_of_subsingleton K) ?_
  intro K _ _ hK
  exact hK.of_central_extension (QuotientGroup.mk' (Subgroup.center K))
    (QuotientGroup.mk'_surjective _) (by rw [QuotientGroup.ker_mk'])

end HZFormalization
