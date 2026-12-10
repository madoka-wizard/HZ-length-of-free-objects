import HZFormalization.LowerCentral
import Mathlib.GroupTheory.Nilpotent

/-! # Comparison with mathlib's zero-based finite series -/

universe u v

namespace HZFormalization

variable (G : Type u) [Group G]

/-- The manuscript's stage `n + 1` is mathlib's finite stage `n`. -/
theorem lowerCentral_natCast_succ (n : ℕ) :
    lowerCentral G (↑(n + 1) : Ordinal.{v}) = lowerCentralSeries G n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Ordinal.natCast_succ, lowerCentral_succ G _ (by simp), ih]
    rfl

/-- Residual nilpotence means that the first infinite lower central term is trivial. -/
def IsResiduallyNilpotent : Prop := lowerCentral G Ordinal.omega0.{0} = ⊥

theorem isResiduallyNilpotent_iff :
    IsResiduallyNilpotent G ↔ (⨅ n, lowerCentralSeries G n) = ⊥ := by
  simp only [IsResiduallyNilpotent, lowerCentral_omega0, lowerCentral_natCast_succ]

end HZFormalization
