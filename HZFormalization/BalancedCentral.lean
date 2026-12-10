import HZFormalization.BalancedEquations
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-! # Central lifting for balanced systems -/

universe u v w

namespace HZFormalization

variable {G : Type u} {J : Type v}

private noncomputable def letterExponentVector : EquationLetter G J → (J →₀ ℤ)
  | .coefficient _ => 0
  | .positive j => Finsupp.single j 1
  | .negative j => Finsupp.single j (-1)

@[simp] private theorem letterExponentVector_apply (letter : EquationLetter G J) (j : J) :
    letterExponentVector letter j = letter.exponent j := by
  classical
  cases letter <;> simp [letterExponentVector, EquationLetter.exponent, Finsupp.single_apply,
    apply_ite]

private noncomputable def exponentVector : EquationWord G J → (J →₀ ℤ)
  | [] => 0
  | letter :: word => letterExponentVector letter + exponentVector word

private theorem exponentVector_apply (word : EquationWord G J) (j : J) :
    exponentVector word j = word.exponent j := by
  induction word with
  | nil => rfl
  | cons letter word ih =>
    change letterExponentVector letter j + exponentVector word j =
      letter.exponent j + EquationWord.exponent j word
    rw [letterExponentVector_apply, ih]

variable [Group G]

private noncomputable def exponentEvaluation (d : J → Subgroup.center G) :
    (J →₀ ℤ) →+ Additive (Subgroup.center G) :=
  Finsupp.liftAddHom (fun j => zmultiplesHom _ (Additive.ofMul (d j)))

private theorem eval_letter_mul_center (letter : EquationLetter G J)
    (d : J → Subgroup.center G) (x : J → G) :
    letter.eval (fun j => (d j : G) * x j) =
      ((exponentEvaluation d (letterExponentVector letter)).toMul : G) * letter.eval x := by
  cases letter with
  | coefficient a => simp [exponentEvaluation, letterExponentVector, EquationLetter.eval]
  | positive j =>
    simp only [exponentEvaluation, letterExponentVector, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, one_zsmul, EquationLetter.eval]
    rfl
  | negative j =>
    simp only [exponentEvaluation, letterExponentVector, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, neg_one_zsmul, EquationLetter.eval, mul_inv_rev]
    exact Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem (d j).property) _

private theorem eval_word_mul_center (word : EquationWord G J)
    (d : J → Subgroup.center G) (x : J → G) :
    word.eval (fun j => (d j : G) * x j) =
      ((exponentEvaluation d (exponentVector word)).toMul : G) * word.eval x := by
  induction word with
  | nil => simp [exponentVector, EquationWord.eval]
  | cons letter word ih =>
    change letter.eval (fun j => (d j : G) * x j) *
        EquationWord.eval (fun j => (d j : G) * x j) word =
      ((exponentEvaluation d (letterExponentVector letter + exponentVector word)).toMul : G) *
        (letter.eval x * EquationWord.eval x word)
    rw [eval_letter_mul_center, ih, map_add]
    let a := (exponentEvaluation d (letterExponentVector letter)).toMul
    let b := (exponentEvaluation d (exponentVector word)).toMul
    change ((a : G) * letter.eval x) * ((b : G) * EquationWord.eval x word) =
      ((a : G) * (b : G)) * (letter.eval x * EquationWord.eval x word)
    have hcomm := Subgroup.mem_center_iff.mp b.property (letter.eval x)
    simp only [mul_assoc]
    rw [← mul_assoc (letter.eval x), hcomm, mul_assoc]

/-- Multiplying the variables by central elements leaves a balanced word unchanged. -/
theorem EquationWord.eval_mul_center_of_exponent_eq_zero (word : EquationWord G J)
    (hword : ∀ j, word.exponent j = 0) (d : J → Subgroup.center G) (x : J → G) :
    word.eval (fun j => (d j : G) * x j) = word.eval x := by
  have hzero : exponentVector word = 0 := Finsupp.ext fun j => by
    rw [exponentVector_apply, hword]
    rfl
  rw [eval_word_mul_center, hzero, map_zero]
  exact one_mul _

variable {H : Type w} [Group H]

/-- Every solution of the system with mapped coefficients lifts uniquely along a surjection
with central kernel. -/
theorem BalancedSystem.existsUnique_lift_of_central_ker (system : BalancedSystem G J)
    (p : G →* H) (hp : Function.Surjective p) (hker : p.ker ≤ Subgroup.center G)
    (y : J → H) (hy : (system.mapCoefficients p).IsSolution y) :
    ∃! z : J → G, system.IsSolution z ∧ p ∘ z = y := by
  choose x hx using fun i => hp (y i)
  have hx' : p ∘ x = y := funext hx
  have hcorrect (i : J) : (system.rhs i).eval x * (x i)⁻¹ ∈ p.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv, ← EquationWord.eval_mapCoefficients, hx', hx i]
    exact mul_inv_eq_one.mpr (hy i).symm
  let c (i : J) : Subgroup.center G :=
    ⟨(system.rhs i).eval x * (x i)⁻¹, hker (hcorrect i)⟩
  let solution (i : J) : G := (c i : G) * x i
  have hsol (i : J) : solution i = (system.rhs i).eval x := by
    simp [solution, c]
  refine ⟨solution, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact (hsol i).trans ((system.rhs i).eval_mul_center_of_exponent_eq_zero
      (system.balanced i) c x).symm
  · funext i
    change p ((c i : G) * x i) = y i
    rw [map_mul, MonoidHom.mem_ker.mp (hcorrect i), one_mul, hx i]
  · rintro z ⟨hz, hpz⟩
    have hdiff (i : J) : z i * (x i)⁻¹ ∈ p.ker := by
      apply MonoidHom.mem_ker.mpr
      rw [map_mul, map_inv, hx i]
      exact mul_inv_eq_one.mpr (congrFun hpz i)
    let d (i : J) : Subgroup.center G := ⟨z i * (x i)⁻¹, hker (hdiff i)⟩
    have hd : (fun i => (d i : G) * x i) = z := by
      funext i
      simp [d]
    funext i
    calc
      z i = (system.rhs i).eval z := hz i
      _ = (system.rhs i).eval x := by
        rw [← hd, (system.rhs i).eval_mul_center_of_exponent_eq_zero (system.balanced i) d x]
      _ = solution i := (hsol i).symm

/-- Unique solvability of balanced systems is preserved by central extensions. -/
theorem hasUniqueBalancedSolutions_of_central_extension (p : G →* H)
    (hp : Function.Surjective p) (hker : p.ker ≤ Subgroup.center G)
    (hH : HasUniqueBalancedSolutions.{w, v} H) : HasUniqueBalancedSolutions.{u, v} G := by
  intro J system
  obtain ⟨y, hy, huniq_y⟩ := hH J (system.mapCoefficients p)
  obtain ⟨x, hx, huniq_x⟩ := system.existsUnique_lift_of_central_ker p hp hker y hy
  exact ⟨x, hx.1, fun z hz => huniq_x z ⟨hz, huniq_y _ (hz.mapCoefficients p)⟩⟩

open scoped commutatorElement

/-- Two solutions coincide if the group has a trivial transfinite lower central term. -/
theorem BalancedSystem.solution_eq_of_lowerCentral_eq_bot {system : BalancedSystem G J}
    {x y : J → G} (hx : system.IsSolution x) (hy : system.IsSolution y)
    {α : Ordinal.{w}} (hα : lowerCentral G α = ⊥) : x = y := by
  have hstage : ∀ β : Ordinal.{w}, ∀ i, x i * (y i)⁻¹ ∈ lowerCentral G β := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero => simp
    | succ β ih =>
      by_cases hβ : β = 0
      · subst β
        simp
      let Q := G ⧸ lowerCentral G (Order.succ β)
      let p : G →* Q := QuotientGroup.mk' _
      have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
      have hcentral (i : J) : p (x i * (y i)⁻¹) ∈ Subgroup.center Q := by
        rw [Subgroup.mem_center_iff]
        intro g
        obtain ⟨a, rfl⟩ := hp g
        apply commutatorElement_eq_one_iff_mul_comm.mp
        rw [← map_commutatorElement, ← MonoidHom.mem_ker]
        change _ ∈ (QuotientGroup.mk' (lowerCentral G (Order.succ β))).ker
        rw [QuotientGroup.ker_mk', lowerCentral_succ G β hβ, Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (ih i)
      let d (i : J) : Subgroup.center Q := ⟨p (x i * (y i)⁻¹), hcentral i⟩
      have hperturb : (fun i => (d i : Q) * (p ∘ y) i) = p ∘ x := by
        funext i
        simp [d, mul_assoc]
      have hx' := hx.mapCoefficients p
      have hy' := hy.mapCoefficients p
      let projected := system.mapCoefficients p
      intro i
      have heq : p (x i) = p (y i) := by
        calc
          (p ∘ x) i = (projected.rhs i).eval (p ∘ x) := hx' i
          _ = (projected.rhs i).eval (p ∘ y) := by
            rw [← hperturb, (projected.rhs i).eval_mul_center_of_exponent_eq_zero
              (projected.balanced i) d (p ∘ y)]
          _ = (p ∘ y) i := (hy' i).symm
      apply (QuotientGroup.eq_one_iff _).mp
      change p (x i * (y i)⁻¹) = 1
      rw [map_mul, map_inv, heq, mul_inv_cancel]
    | limit β hβ ih =>
      intro i
      rw [lowerCentral_limit G β hβ]
      simpa only [Subgroup.mem_iInf] using fun γ hγ => ih γ hγ i
  funext i
  have hi := hstage α i
  rw [hα, Subgroup.mem_bot] at hi
  exact mul_inv_eq_one.mp hi

/-- A balanced system over a transfinitely nilpotent group has at most one solution. -/
theorem BalancedSystem.solution_eq_of_transfinitelyNilpotent {system : BalancedSystem G J}
    {x y : J → G} (hx : system.IsSolution x) (hy : system.IsSolution y)
    (hG : TransfinitelyNilpotent G) : x = y := by
  obtain ⟨α, _, hα⟩ := hG
  exact system.solution_eq_of_lowerCentral_eq_bot hx hy hα

end HZFormalization
