import HZFormalization.RelativeAbelianization
import HZFormalization.RelativeBar

/-!
# Degree-one homology of the kernel bar complex

For a surjection with kernel `N`, the relative bar homology in degree one is
the additive form of `N / [N, G]`. The comparison is specified by sending
the difference `[g n] - [g]` to the class of `n`.
-/

universe u

namespace HZFormalization

open Finsupp

variable {G H : Type u} [Group G] [Group H] (f : G →* H)

/-- A difference of basis vectors in a fiber of the group homomorphism. -/
noncomputable def relativeOneDifference (a b : G) (h : f a = f b) : RelativeBarOne IntegralCoefficients.{u} f :=
  ⟨single a 1 - single b 1, by
    change lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f (single a 1 - single b 1) = 0
    rw [map_sub]
    simp [h]⟩

/-- The analogous difference of degree-two basis vectors. -/
noncomputable def relativeTwoDifference (a b : G × G)
    (h : Prod.map f f a = Prod.map f f b) : RelativeBarTwo IntegralCoefficients.{u} f :=
  ⟨single a 1 - single b 1, by
    change lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} (Prod.map f f) (single a 1 - single b 1) = 0
    rw [map_sub]
    simp [h]⟩

@[simp] theorem coe_relativeTwoDifference (a b : G × G) (h) :
    (relativeTwoDifference f a b h : G × G →₀ IntegralCoefficients.{u}) = single a 1 - single b 1 := rfl

/-- The degree-one chain `[g n] - [g]`, for `n` in the kernel. -/
noncomputable def relativeOneStep (g : G) (n : f.ker) : RelativeBarOne IntegralCoefficients.{u} f :=
  relativeOneDifference f (g * n.val) g (by rw [map_mul, n.property, mul_one])

@[simp] theorem coe_relativeOneStep (g : G) (n : f.ker) :
    (relativeOneStep f g n : G →₀ IntegralCoefficients.{u}) = single (g * n.val) 1 - single g 1 := rfl

@[simp] theorem relativeOneStep_one (g : G) : relativeOneStep f g 1 = 0 := by
  apply Subtype.ext
  simp

/-- A common fiber gives an element of the kernel by taking the right difference. -/
def fiberKernelElement (a b : G) (h : f a = f b) : f.ker :=
  ⟨b⁻¹ * a, by change f (b⁻¹ * a) = 1; simp [h]⟩

theorem relativeOneDifference_eq_step (a b : G) (h : f a = f b) :
    relativeOneDifference f a b h = relativeOneStep f b (fiberKernelElement f a b h) := by
  apply Subtype.ext
  simp [relativeOneDifference, fiberKernelElement]

private theorem step_pair_same_fiber (g h : G) (n m : f.ker) :
    Prod.map f f (g * n.val, h * m.val) = Prod.map f f (g, h) := by
  change (f (g * n.val), f (h * m.val)) = (f g, f h)
  rw [map_mul, map_mul, n.property, m.property, mul_one, mul_one]

/-- Boundary formula for the difference `[g n, h m] - [g, h]`. -/
theorem relativeBarBoundary_step_pair (g h : G) (n m : f.ker) :
    relativeBarBoundary IntegralCoefficients.{u} f
        (relativeTwoDifference f (g * n.val, h * m.val) (g, h) (step_pair_same_fiber f g h n m)) =
      relativeOneStep f h m -
        relativeOneStep f (g * h) (RelativeAbelianization.conjugate f.ker h⁻¹ n * m) +
        relativeOneStep f g n := by
  apply Subtype.ext
  simp only [coe_relativeBarBoundary, coe_relativeTwoDifference, Submodule.coe_add,
    Submodule.coe_sub, coe_relativeOneStep, Subgroup.coe_mul, RelativeAbelianization.coe_conjugate,
    inv_inv, map_sub, trivialBarBoundary_single]
  have heq : g * h * (h⁻¹ * n.val * h * m.val) = (g * n.val) * (h * m.val) := by
    simp [mul_assoc]
  rw [heq]
  abel

/-- The class of a degree-one chain in the relative homology. -/
noncomputable def relativeBarClass : RelativeBarOne IntegralCoefficients.{u} f →ₗ[IntegralCoefficients.{u}] RelativeBarH1 IntegralCoefficients.{u} f :=
  (LinearMap.range (relativeBarBoundary IntegralCoefficients.{u} f)).mkQ

@[simp] theorem relativeBarClass_boundary (x : RelativeBarTwo IntegralCoefficients.{u} f) :
    relativeBarClass f (relativeBarBoundary IntegralCoefficients.{u} f x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

/-- The homology class of the chain `[g n] - [g]`. -/
noncomputable def relativeStepClass (g : G) (n : f.ker) : RelativeBarH1 IntegralCoefficients.{u} f :=
  relativeBarClass f (relativeOneStep f g n)

@[simp] theorem relativeStepClass_one (g : G) : relativeStepClass f g 1 = 0 := by
  simp [relativeStepClass]

theorem relativeStepClass_relation (g h : G) (n m : f.ker) :
    relativeStepClass f (g * h) (RelativeAbelianization.conjugate f.ker h⁻¹ n * m) =
      relativeStepClass f h m + relativeStepClass f g n := by
  have hb := congrArg (relativeBarClass f) (relativeBarBoundary_step_pair f g h n m)
  simp only [relativeBarClass_boundary, map_sub, map_add] at hb
  change 0 = relativeStepClass f h m -
    relativeStepClass f (g * h) (RelativeAbelianization.conjugate f.ker h⁻¹ n * m) +
    relativeStepClass f g n at hb
  apply (sub_eq_zero.mp _).symm
  rw [add_sub_right_comm]
  exact hb.symm

theorem relativeStepClass_base (g : G) (n : f.ker) :
    relativeStepClass f g n = relativeStepClass f 1 n := by
  simpa using relativeStepClass_relation f g 1 1 n

theorem relativeStepClass_mul (n m : f.ker) :
    relativeStepClass f 1 (n * m) = relativeStepClass f 1 n + relativeStepClass f 1 m := by
  simpa [add_comm] using relativeStepClass_relation f 1 1 n m

theorem relativeStepClass_conjugate (g : G) (n : f.ker) :
    relativeStepClass f 1 (RelativeAbelianization.conjugate f.ker g n) = relativeStepClass f 1 n := by
  have h := relativeStepClass_relation f 1 g⁻¹ n 1
  simpa [relativeStepClass_base f g⁻¹] using h

/-- The homomorphism from relative abelianization to kernel homology. -/
noncomputable def relativeAbelianizationToBar :
    Additive (RelativeAbelianization f.ker) →+ RelativeBarH1 IntegralCoefficients.{u} f :=
  (RelativeAbelianization.lift
    ({ toFun := fun n => Multiplicative.ofAdd (relativeStepClass f 1 n)
       map_one' := relativeStepClass_one f 1
       map_mul' := relativeStepClass_mul f } : f.ker →* Multiplicative (RelativeBarH1 IntegralCoefficients.{u} f))
    (relativeStepClass_conjugate f)).toAdditive

@[simp] theorem relativeAbelianizationToBar_of (n : f.ker) :
    relativeAbelianizationToBar f (Additive.ofMul (RelativeAbelianization.of f.ker n)) =
      relativeStepClass f 1 n := rfl

local instance relativeAbelianizationModule : Module IntegralCoefficients.{u} (Additive (RelativeAbelianization f.ker)) :=
  Module.compHom _ (ULift.ringEquiv : IntegralCoefficients.{u} ≃+* ℤ).toRingHom

private def sectionKernelElement (s : H → G) (hs : Function.RightInverse s f) (g : G) : f.ker :=
  fiberKernelElement f g (s (f g)) (hs (f g)).symm

private noncomputable def evaluateSection (s : H → G) (hs : Function.RightInverse s f) :
    (G →₀ IntegralCoefficients.{u}) →ₗ[IntegralCoefficients.{u}] Additive (RelativeAbelianization f.ker) :=
  Finsupp.linearCombination IntegralCoefficients.{u} fun g =>
    (Additive.ofMul (RelativeAbelianization.of f.ker (sectionKernelElement f s hs g)))

private theorem evaluateSection_single (s : H → G) (hs : Function.RightInverse s f) (g : G) :
    evaluateSection f s hs (single g 1) =
      Additive.ofMul (RelativeAbelianization.of f.ker (sectionKernelElement f s hs g)) := by
  rw [evaluateSection, Finsupp.linearCombination_single]
  exact one_smul (IntegralCoefficients.{u}) _

private theorem evaluateSection_step (s : H → G) (hs : Function.RightInverse s f) (g : G)
    (n : f.ker) :
    evaluateSection f s hs (relativeOneStep f g n : G →₀ IntegralCoefficients.{u}) =
      Additive.ofMul (RelativeAbelianization.of f.ker n) := by
  have h : sectionKernelElement f s hs (g * n.val) = sectionKernelElement f s hs g * n := by
    apply Subtype.ext
    change (s (f (g * n.val)))⁻¹ * (g * n.val) = ((s (f g))⁻¹ * g) * n.val
    rw [map_mul, n.property, mul_one, mul_assoc]
  rw [coe_relativeOneStep, map_sub, evaluateSection_single, evaluateSection_single, h, map_mul]
  change (_ + _ : Additive (RelativeAbelianization f.ker)) - _ = _
  exact add_sub_cancel_left _ _

private theorem evaluateSection_boundary (hf : Function.Surjective f) (s : H → G)
    (hs : Function.RightInverse s f) (x : RelativeBarTwo IntegralCoefficients.{u} f) :
    evaluateSection f s hs (relativeBarBoundary IntegralCoefficients.{u} f x : G →₀ IntegralCoefficients.{u}) = 0 := by
  let k := (evaluateSection f s hs).comp (trivialBarBoundary IntegralCoefficients.{u} G)
  have hle : RelativeBarTwo IntegralCoefficients.{u} f ≤ k.ker := by
    refine (relativeBarTwo_eq_span IntegralCoefficients.{u} f hf).le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨a, b⟩, ⟨g, h⟩, hgh, rfl⟩
    have h₁ : f a = f g := congrArg Prod.fst hgh
    have h₂ : f b = f h := congrArg Prod.snd hgh
    let n := fiberKernelElement f a g h₁
    let m := fiberKernelElement f b h h₂
    have ha : a = g * n.val := by simp [n, fiberKernelElement]
    have hb : b = h * m.val := by simp [m, fiberKernelElement]
    change evaluateSection f s hs (trivialBarBoundary IntegralCoefficients.{u} G (single (a, b) 1 - single (g, h) 1)) = 0
    have hbd := congrArg (fun z : RelativeBarOne IntegralCoefficients.{u} f => (z : G →₀ IntegralCoefficients.{u}))
      (relativeBarBoundary_step_pair f g h n m)
    simp only [coe_relativeBarBoundary, coe_relativeTwoDifference] at hbd
    calc
      _ = evaluateSection f s hs (trivialBarBoundary IntegralCoefficients.{u} G
          (single (g * n.val, h * m.val) 1 - single (g, h) 1)) := by
        exact congrArg (fun p => evaluateSection f s hs
          (trivialBarBoundary IntegralCoefficients.{u} G (single p 1 - single (g, h) 1))) (Prod.ext ha hb)
      _ = 0 := by
        rw [hbd]
        simp only [Submodule.coe_add, Submodule.coe_sub, map_add, map_sub, evaluateSection_step, map_mul,
          RelativeAbelianization.of_conjugate]
        let a : Additive (RelativeAbelianization f.ker) :=
          Additive.ofMul (RelativeAbelianization.of f.ker n)
        let b : Additive (RelativeAbelianization f.ker) :=
          Additive.ofMul (RelativeAbelianization.of f.ker m)
        change b - (a + b) + a = 0
        abel
  exact hle x.property

/-- Evaluation on fiber differences, descended to relative homology. -/
noncomputable def relativeBarToAbelianization (hf : Function.Surjective f) :
    RelativeBarH1 IntegralCoefficients.{u} f →ₗ[IntegralCoefficients.{u}] Additive (RelativeAbelianization f.ker) :=
  (LinearMap.range (relativeBarBoundary IntegralCoefficients.{u} f)).liftQ
    ((evaluateSection f (Function.surjInv hf) (Function.rightInverse_surjInv hf)).comp
      (RelativeBarOne IntegralCoefficients.{u} f).subtype)
    (by rintro _ ⟨x, rfl⟩; exact evaluateSection_boundary f hf _ _ x)

@[simp] theorem relativeBarToAbelianization_step (hf : Function.Surjective f) (g : G) (n : f.ker) :
    relativeBarToAbelianization f hf (relativeStepClass f g n) =
      Additive.ofMul (RelativeAbelianization.of f.ker n) :=
  evaluateSection_step f (Function.surjInv hf) (Function.rightInverse_surjInv hf) g n

private noncomputable def relativeAbelianizationToBarLinear :
    Additive (RelativeAbelianization f.ker) →ₗ[IntegralCoefficients.{u}] RelativeBarH1 IntegralCoefficients.{u} f where
  __ := relativeAbelianizationToBar f
  map_smul' r x := by
    obtain ⟨r⟩ := r
    change relativeAbelianizationToBar f (r • x) = (r : IntegralCoefficients.{u}) •
      relativeAbelianizationToBar f x
    rw [Int.cast_smul_eq_zsmul, map_zsmul]

private theorem relativeBarOne_linearMap_ext {A : Type*} [AddCommGroup A]
    [Module IntegralCoefficients.{u} A] (hf : Function.Surjective f)
    (F F' : RelativeBarOne IntegralCoefficients.{u} f →ₗ[IntegralCoefficients.{u}] A)
    (h : ∀ a b (hab : f a = f b),
      F (relativeOneDifference f a b hab) = F' (relativeOneDifference f a b hab)) : F = F' := by
  let T := LinearMap.ker (F - F')
  have hle : RelativeBarOne IntegralCoefficients.{u} f ≤ T.map (RelativeBarOne IntegralCoefficients.{u} f).subtype := by
    refine (relativeBarOne_eq_span IntegralCoefficients.{u} f hf).le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, b, hab, rfl⟩
    exact ⟨relativeOneDifference f a b hab, sub_eq_zero.mpr (h a b hab), rfl⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy, hyx⟩ := hle x.property
  have hxy : y = x := Subtype.ext hyx
  subst y
  exact sub_eq_zero.mp (show F x - F' x = 0 from hy)

/-- The degree-one homology of the kernel of the integral bar comparison is
the ambient conjugation coinvariant group of the kernel. -/
noncomputable def relativeBarH1Equiv (hf : Function.Surjective f) :
    RelativeBarH1 IntegralCoefficients.{u} f ≃+ Additive (RelativeAbelianization f.ker) where
  __ := (relativeBarToAbelianization f hf).toAddMonoidHom
  invFun := relativeAbelianizationToBar f
  left_inv x := by
    obtain ⟨y, rfl⟩ := (LinearMap.range (relativeBarBoundary IntegralCoefficients.{u} f)).mkQ_surjective x
    let F := (relativeAbelianizationToBarLinear f).comp
      ((relativeBarToAbelianization f hf).comp (relativeBarClass f))
    have h : F = relativeBarClass f := by
      apply relativeBarOne_linearMap_ext f hf
      intro a b hab
      rw [relativeOneDifference_eq_step]
      change relativeAbelianizationToBar f
        (relativeBarToAbelianization f hf (relativeStepClass f b _)) = relativeStepClass f b _
      rw [relativeBarToAbelianization_step, relativeAbelianizationToBar_of, relativeStepClass_base f b]
    exact LinearMap.congr_fun h y
  right_inv x := by
    obtain ⟨n, hn⟩ := RelativeAbelianization.of_surjective f.ker x.toMul
    change Additive.ofMul (RelativeAbelianization.of f.ker n) = x at hn
    subst x
    change relativeBarToAbelianization f hf
      (relativeAbelianizationToBar f (Additive.ofMul (RelativeAbelianization.of f.ker n))) = _
    rw [relativeAbelianizationToBar_of, relativeBarToAbelianization_step]

@[simp] theorem relativeBarH1Equiv_step (hf : Function.Surjective f) (g : G) (n : f.ker) :
    relativeBarH1Equiv f hf (relativeStepClass f g n) =
      Additive.ofMul (RelativeAbelianization.of f.ker n) :=
  relativeBarToAbelianization_step f hf g n

section Naturality

variable {G' H' : Type u} [Group G'] [Group H'] (f' : G' →* H')
  (a : G →* G') (b : H →* H') (h : f'.comp a = b.comp f)

include h in
/-- A commuting square of group maps carries the kernel of its first row into the second. -/
theorem ker_le_comap_of_square : f.ker ≤ f'.ker.comap a := by
  intro x hx
  change f' (a x) = 1
  have hx' : f x = 1 := hx
  change (f'.comp a) x = 1
  rw [h, MonoidHom.comp_apply, hx', map_one]

/-- The induced map on degree-one kernel chains for a commuting square. -/
noncomputable def relativeBarOneMap : RelativeBarOne IntegralCoefficients.{u} f →ₗ[IntegralCoefficients.{u}] RelativeBarOne IntegralCoefficients.{u} f' :=
  (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} a).restrict fun x hx => by
    have heq : (f' : G' → H') ∘ a = (b : H → H') ∘ f :=
      funext fun g => DFunLike.congr_fun h g
    change ((lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f').comp
      (lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} a)) x = 0
    rw [← lmapDomain_comp, heq, lmapDomain_comp, LinearMap.comp_apply]
    have hx' : lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} f x = 0 := hx
    rw [hx', map_zero]

@[simp] theorem coe_relativeBarOneMap (x : RelativeBarOne IntegralCoefficients.{u} f) :
    (relativeBarOneMap f f' a b h x : G' →₀ IntegralCoefficients.{u}) = lmapDomain IntegralCoefficients.{u} IntegralCoefficients.{u} a x.val := rfl

theorem relativeBarOneMap_step (g : G) (n : f.ker) :
    relativeBarOneMap f f' a b h (relativeOneStep f g n) =
      relativeOneStep f' (a g) (RelativeAbelianization.subgroupMap a
        (ker_le_comap_of_square f f' a b h) n) := by
  apply Subtype.ext
  rw [coe_relativeBarOneMap, coe_relativeOneStep, coe_relativeOneStep, map_sub]
  simp [map_mul]

private noncomputable def relativeAbelianizationLinearMap :
    Additive (RelativeAbelianization f.ker) →ₗ[IntegralCoefficients.{u}] Additive (RelativeAbelianization f'.ker) where
  __ := (RelativeAbelianization.map a (ker_le_comap_of_square f f' a b h)).toAdditive
  map_smul' r x := by
    obtain ⟨r⟩ := r
    let m := (RelativeAbelianization.map a (ker_le_comap_of_square f f' a b h)).toAdditive
    change m (r • x) = r • m x
    rw [map_zsmul]

/-- On a relative cycle, the identification with kernel coinvariants is natural. -/
theorem relativeBarH1Equiv_natural_class (hf : Function.Surjective f) (hf' : Function.Surjective f')
    (x : RelativeBarOne IntegralCoefficients.{u} f) :
    relativeBarH1Equiv f' hf' (relativeBarClass f' (relativeBarOneMap f f' a b h x)) =
      (RelativeAbelianization.map a (ker_le_comap_of_square f f' a b h)).toAdditive
        (relativeBarH1Equiv f hf (relativeBarClass f x)) := by
  let F := (relativeBarToAbelianization f' hf').comp
    ((relativeBarClass f').comp (relativeBarOneMap f f' a b h))
  let F' := (relativeAbelianizationLinearMap f f' a b h).comp
    ((relativeBarToAbelianization f hf).comp (relativeBarClass f))
  have heq : F = F' := by
    apply relativeBarOne_linearMap_ext f hf
    intro c d hcd
    rw [relativeOneDifference_eq_step]
    dsimp only [F, F', LinearMap.comp_apply]
    rw [relativeBarOneMap_step]
    change relativeBarToAbelianization f' hf' (relativeStepClass f' (a d) _) =
      (RelativeAbelianization.map a (ker_le_comap_of_square f f' a b h)).toAdditive
        (relativeBarToAbelianization f hf (relativeStepClass f d _))
    rw [relativeBarToAbelianization_step, relativeBarToAbelianization_step]
    exact congrArg Additive.ofMul (RelativeAbelianization.map_of a _ _).symm
  exact LinearMap.congr_fun heq x

end Naturality

end HZFormalization
