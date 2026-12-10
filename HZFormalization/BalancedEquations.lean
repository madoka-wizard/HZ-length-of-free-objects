import HZFormalization.LowerCentral
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Int.Defs

/-! # Balanced systems of group equations -/

universe u v w

namespace HZFormalization

/-- A coefficient or a signed variable in a group word. -/
inductive EquationLetter (K : Type u) (J : Type v) where
  | coefficient (a : K)
  | positive (j : J)
  | negative (j : J)

/-- A group word with coefficients in `K` and variables indexed by `J`. -/
abbrev EquationWord (K : Type u) (J : Type v) := List (EquationLetter K J)

namespace EquationLetter

variable {K : Type u} {J : Type v} {L : Type w}

/-- Replace the coefficients without changing the signed variables. -/
def mapCoefficients (f : K → L) : EquationLetter K J → EquationLetter L J
  | .coefficient a => .coefficient (f a)
  | .positive j => .positive j
  | .negative j => .negative j

/-- The letter representing the inverse of a coefficient or signed variable. -/
def inverse [Group K] : EquationLetter K J → EquationLetter K J
  | .coefficient a => .coefficient a⁻¹
  | .positive j => .negative j
  | .negative j => .positive j

/-- The contribution of one letter to the exponent sum of a variable. -/
noncomputable def exponent (j : J) (letter : EquationLetter K J) : ℤ := by
  classical
  exact match letter with
    | .coefficient _ => 0
    | .positive i => if i = j then 1 else 0
    | .negative i => if i = j then -1 else 0

@[simp] theorem exponent_mapCoefficients (f : K → L) (j : J) (letter : EquationLetter K J) :
    (letter.mapCoefficients f).exponent j = letter.exponent j := by
  cases letter <;> rfl

@[simp] theorem exponent_inverse [Group K] (j : J) (letter : EquationLetter K J) :
    letter.inverse.exponent j = -letter.exponent j := by
  cases letter <;> simp [inverse, exponent, apply_ite]

/-- Evaluate a letter under an assignment of group elements to variables. -/
def eval [Group K] (x : J → K) : EquationLetter K J → K
  | .coefficient a => a
  | .positive j => x j
  | .negative j => (x j)⁻¹

@[simp] theorem eval_mapCoefficients [Group K] [Group L] (f : K →* L) (x : J → K)
    (letter : EquationLetter K J) :
    (letter.mapCoefficients f).eval (f ∘ x) = f (letter.eval x) := by
  cases letter <;> simp [mapCoefficients, eval]

@[simp] theorem eval_inverse [Group K] (x : J → K) (letter : EquationLetter K J) :
    letter.inverse.eval x = (letter.eval x)⁻¹ := by
  cases letter <;> simp [inverse, eval]

end EquationLetter

namespace EquationWord

variable {K : Type u} {J : Type v} {L : Type w}

/-- Apply a coefficient map to a finite word. -/
def mapCoefficients (f : K → L) (word : EquationWord K J) : EquationWord L J :=
  word.map (EquationLetter.mapCoefficients f)

@[simp] theorem mapCoefficients_id (word : EquationWord K J) :
    word.mapCoefficients id = word := by
  induction word with
  | nil => rfl
  | cons letter word ih =>
    change EquationLetter.mapCoefficients id letter :: EquationWord.mapCoefficients id word = letter :: word
    rw [ih]
    cases letter <;> rfl

theorem mapCoefficients_comp {M : Type*} (g : L → M) (f : K → L) (word : EquationWord K J) :
    (word.mapCoefficients f).mapCoefficients g = word.mapCoefficients (g ∘ f) := by
  simp only [mapCoefficients, List.map_map]
  congr 1
  funext letter
  cases letter <;> rfl

/-- Invert the letters and reverse their order. -/
def inverse [Group K] (word : EquationWord K J) : EquationWord K J :=
  word.reverse.map EquationLetter.inverse

/-- The sum of signed occurrences of the specified variable in a word. -/
noncomputable def exponent (j : J) (word : EquationWord K J) : ℤ :=
  (word.map (EquationLetter.exponent j)).sum

@[simp] theorem exponent_append (j : J) (a b : EquationWord K J) :
    (a ++ b : EquationWord K J).exponent j = a.exponent j + b.exponent j := by
  simp [exponent]

@[simp] theorem exponent_inverse [Group K] (j : J) (word : EquationWord K J) :
    word.inverse.exponent j = -word.exponent j := by
  induction word with
  | nil => simp [inverse, exponent]
  | cons letter word ih =>
    have h : inverse (letter :: word) = inverse word ++ [letter.inverse] := by
      simp [inverse]
    rw [h, exponent_append, ih]
    simp [exponent, add_comm]

@[simp] theorem exponent_mapCoefficients (f : K → L) (j : J) (word : EquationWord K J) :
    (word.mapCoefficients f).exponent j = word.exponent j := by
  simp [mapCoefficients, exponent, List.map_map, Function.comp_def]

/-- Evaluate a word by multiplying its letters in order. -/
def eval [Group K] (x : J → K) (word : EquationWord K J) : K :=
  (word.map (EquationLetter.eval x)).prod

@[simp] theorem eval_append [Group K] (x : J → K) (a b : EquationWord K J) :
    (a ++ b : EquationWord K J).eval x = a.eval x * b.eval x := by
  simp [eval]

@[simp] theorem eval_inverse [Group K] (x : J → K) (word : EquationWord K J) :
    word.inverse.eval x = (word.eval x)⁻¹ := by
  induction word with
  | nil => simp [inverse, eval]
  | cons letter word ih =>
    have h : inverse (letter :: word) = inverse word ++ [letter.inverse] := by
      simp [inverse]
    rw [h, eval_append, ih]
    simp [eval, mul_inv_rev]

@[simp] theorem eval_mapCoefficients [Group K] [Group L] (f : K →* L) (x : J → K)
    (word : EquationWord K J) :
    (word.mapCoefficients f).eval (f ∘ x) = f (word.eval x) := by
  induction word with
  | nil => simp [mapCoefficients, eval]
  | cons letter word ih =>
    change (letter.mapCoefficients f).eval (f ∘ x) * (mapCoefficients f word).eval (f ∘ x) =
      f (letter.eval x * eval x word)
    rw [EquationLetter.eval_mapCoefficients, ih, map_mul]

end EquationWord

/-- A family of equations, one per variable, whose right-hand words have exponent sum zero in
all variables. Each word is finite, while the index type of the system is arbitrary. -/
@[ext] structure BalancedSystem (K : Type u) (J : Type v) where
  rhs : J → EquationWord K J
  balanced : ∀ i j, (rhs i).exponent j = 0

namespace BalancedSystem

variable {K : Type u} {J : Type v} {L : Type w}

/-- Map the coefficients of every equation. -/
def mapCoefficients (f : K → L) (system : BalancedSystem K J) : BalancedSystem L J where
  rhs i := (system.rhs i).mapCoefficients f
  balanced i j := by simpa using system.balanced i j

@[simp] theorem mapCoefficients_id (system : BalancedSystem K J) :
    system.mapCoefficients id = system := by
  apply BalancedSystem.ext
  funext j
  exact EquationWord.mapCoefficients_id (system.rhs j)

theorem mapCoefficients_comp {M : Type*} (g : L → M) (f : K → L) (system : BalancedSystem K J) :
    (system.mapCoefficients f).mapCoefficients g = system.mapCoefficients (g ∘ f) := by
  apply BalancedSystem.ext
  funext j
  exact EquationWord.mapCoefficients_comp g f (system.rhs j)

/-- A solution evaluates every right-hand word to the value of its left-hand variable. -/
def IsSolution [Group K] (system : BalancedSystem K J) (x : J → K) : Prop :=
  ∀ i, x i = (system.rhs i).eval x

/-- A homomorphism carries solutions to solutions of the system with mapped coefficients. -/
theorem IsSolution.mapCoefficients [Group K] [Group L] {system : BalancedSystem K J}
    {x : J → K} (h : system.IsSolution x) (f : K →* L) :
    (system.mapCoefficients f).IsSolution (f ∘ x) := by
  intro i
  change f (x i) = ((system.rhs i).mapCoefficients f).eval (f ∘ x)
  rw [EquationWord.eval_mapCoefficients, h i]

variable [Group K]

/-- The balanced recurrence in Lemma 2.5. -/
def conjugationRecurrence (e : K) : BalancedSystem K ℕ where
  rhs i := [.coefficient e, .positive (i + 1), .coefficient e⁻¹, .negative (i + 1)]
  balanced i j := by
    by_cases h : i + 1 = j <;> simp [EquationWord.exponent, EquationLetter.exponent, h]

@[simp] theorem isSolution_conjugationRecurrence (e : K) (x : ℕ → K) :
    (conjugationRecurrence e).IsSolution x ↔
      ∀ i, x i = e * x (i + 1) * e⁻¹ * (x (i + 1))⁻¹ := by
  simp [IsSolution, conjugationRecurrence, EquationWord.eval, EquationLetter.eval, mul_assoc]

/-- The balanced recurrence of equation (6.12), with binary exponents. -/
def forcedConjugationRecurrence (δ h : K) (ε : ℕ → Bool) : BalancedSystem K ℕ where
  rhs i := .coefficient (δ ^ (ε i).toNat) :: (conjugationRecurrence h).rhs i
  balanced i j := by
    simpa [EquationWord.exponent, EquationLetter.exponent] using
      (conjugationRecurrence h).balanced i j

@[simp] theorem isSolution_forcedConjugationRecurrence (δ h : K) (ε : ℕ → Bool) (x : ℕ → K) :
    (forcedConjugationRecurrence δ h ε).IsSolution x ↔
      ∀ i, x i = δ ^ (ε i).toNat * h * x (i + 1) * h⁻¹ * (x (i + 1))⁻¹ := by
  simp [IsSolution, forcedConjugationRecurrence, conjugationRecurrence, EquationWord.eval,
    EquationLetter.eval, mul_assoc]

/-- Killing the forcing element sends a forced solution to an unforced solution. -/
theorem IsSolution.map_forcedConjugationRecurrence_of_eq_one [Group L] {δ h : K} {ε : ℕ → Bool}
    {x : ℕ → K} (hx : (forcedConjugationRecurrence δ h ε).IsSolution x)
    (f : K →* L) (hδ : f δ = 1) :
    (conjugationRecurrence (f h)).IsSolution (f ∘ x) := by
  rw [isSolution_forcedConjugationRecurrence] at hx
  rw [isSolution_conjugationRecurrence]
  intro i
  simpa [hδ] using congrArg f (hx i)

/-- The recurrence in Lemma 2.5 has only the trivial solution once a lower central term
is trivial. -/
theorem isSolution_conjugationRecurrence_iff_eq_one {α : Ordinal.{v}}
    (hα : lowerCentral K α = ⊥) (e : K) (x : ℕ → K) :
    (conjugationRecurrence e).IsSolution x ↔ ∀ i, x i = 1 := by
  rw [isSolution_conjugationRecurrence]
  constructor
  · intro hx
    exact eq_one_of_commutator_recurrence e (fun i => i + 1) x hx hα
  · intro hx i
    simp [hx]

/-- The image of a solution of equation (6.12) is trivial in a transfinitely nilpotent
target that kills the forcing element. -/
theorem IsSolution.mem_ker_of_forcedConjugationRecurrence [Group L] {δ h : K} {ε : ℕ → Bool}
    {x : ℕ → K} (hx : (forcedConjugationRecurrence δ h ε).IsSolution x)
    (f : K →* L) (hδ : f δ = 1) {α : Ordinal.{v}} (hα : lowerCentral L α = ⊥) :
    ∀ i, x i ∈ f.ker := by
  intro i
  have hfx := hx.map_forcedConjugationRecurrence_of_eq_one f hδ
  exact MonoidHom.mem_ker.mpr ((isSolution_conjugationRecurrence_iff_eq_one hα _ _).mp hfx i)

end BalancedSystem

/-- Unique solvability of all balanced systems, with the index universe independent of the
group universe. -/
def HasUniqueBalancedSolutions (K : Type u) [Group K] : Prop :=
  ∀ (J : Type v) (system : BalancedSystem K J), ∃! x, system.IsSolution x

open scoped commutatorElement

/-- A fixed lower central term would give a balanced system with both the inclusion and the
trivial assignment as solutions. -/
theorem transfinitelyNilpotent_of_hasUniqueBalancedSolutions {G : Type u} [Group G]
    (hG : HasUniqueBalancedSolutions.{u, u} G) : TransfinitelyNilpotent G := by
  apply transfinitelyNilpotent_of_no_fixed_normal G
  intro N _ hN
  let W : Subgroup G :=
    { carrier := {g | ∃ word : EquationWord G N,
        (∀ j, word.exponent j = 0) ∧ word.eval (fun _ => 1) = 1 ∧
          word.eval (fun n => n.val) = g}
      one_mem' := ⟨[], by simp [EquationWord.exponent], rfl, rfl⟩
      mul_mem' := by
        rintro g h ⟨a, ha, ha1, hag⟩ ⟨b, hb, hb1, hbh⟩
        exact ⟨a ++ b, by simp [ha, hb], by simp [ha1, hb1], by simp [hag, hbh]⟩
      inv_mem' := by
        rintro g ⟨a, ha, ha1, hag⟩
        exact ⟨a.inverse, by simp [ha], by simp [ha1], by simp [hag]⟩ }
  have hNW : N ≤ W := by
    rw [← hN]
    apply Subgroup.commutator_le.mpr
    intro n hn g _
    let j : N := ⟨n, hn⟩
    refine ⟨[.positive j, .coefficient g, .negative j, .coefficient g⁻¹], ?_, ?_, ?_⟩
    · intro i
      by_cases h : j = i <;> simp [EquationWord.exponent, EquationLetter.exponent, h]
    · simp [EquationWord.eval, EquationLetter.eval]
    · simp [EquationWord.eval, EquationLetter.eval, commutatorElement_def, j, mul_assoc]
  choose word hbal htrivial hinclusion using fun n : N => hNW n.property
  let system : BalancedSystem G N := ⟨word, hbal⟩
  have hincl : system.IsSolution (fun n => n.val) := fun n => (hinclusion n).symm
  have hone : system.IsSolution (fun _ => 1) := fun n => (htrivial n).symm
  obtain ⟨solution, _, huniq⟩ := hG N system
  have h := (huniq _ hincl).trans (huniq _ hone).symm
  exact le_bot_iff.mp (fun n hn => Subgroup.mem_bot.mpr (congrFun h ⟨n, hn⟩))

end HZFormalization
