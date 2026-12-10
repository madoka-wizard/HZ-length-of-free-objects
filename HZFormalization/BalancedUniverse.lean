import HZFormalization.BalancedLocality
import HZFormalization.BalancedRestriction
import Mathlib.Data.Countable.Small

/-! # Homological locality is invariant under a change of universe -/

universe u v w

namespace HZFormalization

namespace HasUniqueBalancedSolutions

variable {K : Type u} [Group K]

/-- Countable systems can be indexed in any universe. -/
theorem existsUnique_of_countable (hK : HasUniqueBalancedSolutions.{u, v} K)
    {J : Type w} [Countable J] (system : BalancedSystem K J) :
    ∃! x, system.IsSolution x := by
  letI : Small.{v} J := inferInstance
  let e := equivShrink.{v} J
  obtain ⟨x, hx, huniq⟩ := hK _ (system.reindex e)
  refine ⟨x ∘ e, (system.isSolution_reindex_iff e x).mp hx, ?_⟩
  intro y hy
  let y' := y ∘ e.symm
  have hy' : (system.reindex e).IsSolution y' := (system.isSolution_reindex_iff e y').mpr (by
    simpa only [y', Function.comp_def, Equiv.symm_apply_apply] using hy)
  funext j
  have h := congrFun (huniq y' hy') (e j)
  simpa only [y', Function.comp_def, Equiv.symm_apply_apply] using h

/-- Unique solvability is independent of the index universe. Solve each countable closed
subsystem and use uniqueness to make its values agree with every smaller subsystem. -/
theorem changeIndexUniverse (hK : HasUniqueBalancedSolutions.{u, v} K) :
    HasUniqueBalancedSolutions.{u, w} K := by
  intro J system
  have hsolve (i : J) :
      ∃! x, (system.restrict (system.forwardClosure_closed i)).IsSolution x := by
    letI : Countable (system.forwardClosure i) := (system.forwardClosure_countable i).to_subtype
    exact hK.existsUnique_of_countable _
  choose f hf huniq using hsolve
  let root (i : J) : system.forwardClosure i := ⟨i, system.mem_forwardClosure i⟩
  let x (i : J) := f i (root i)
  have hglue (i : J) (j : system.forwardClosure i) : f i j = x j.val := by
    have hsub := system.forwardClosure_subset (system.forwardClosure_closed i) j.property
    have hi : ((system.restrict (system.forwardClosure_closed i)).mapCoefficients (id : K → K)).IsSolution
        (f i) := by simpa only [BalancedSystem.mapCoefficients_id] using hf i
    have h : (system.restrict (system.forwardClosure_closed j.val)).IsSolution
        (fun a => f i ⟨a.val, hsub a.property⟩) := by
      simpa only [BalancedSystem.mapCoefficients_id] using system.restrict_solution
        (system.forwardClosure_closed j.val) (system.forwardClosure_closed i) hsub (id : K → K) hi
    exact congrFun (huniq j.val _ h) (root j.val)
  refine ⟨x, ?_, ?_⟩
  · intro i
    exact (hf i (root i)).trans
      (system.restrict_rhs_eval_of_agree (system.forwardClosure_closed i) (hglue i) (root i))
  · intro y hy
    funext i
    exact congrFun (huniq i _ (hy.restrict (system.forwardClosure_closed i))) (root i)

/-- An isomorphism transports unique balanced solvability, even across group universes. -/
theorem of_mulEquiv {L : Type w} [Group L] (hK : HasUniqueBalancedSolutions.{u, v} K)
    (e : K ≃* L) : HasUniqueBalancedSolutions.{w, v} L := by
  intro J system
  let system' := system.mapCoefficients e.symm
  obtain ⟨x, hx, huniq⟩ := hK J system'
  have hmap : (e : K → L) ∘ e.symm = id := funext e.apply_symm_apply
  have hx' := hx.mapCoefficients e.toMonoidHom
  change ((system.mapCoefficients e.symm).mapCoefficients (e : K → L)).IsSolution (e ∘ x) at hx'
  rw [BalancedSystem.mapCoefficients_comp, hmap, BalancedSystem.mapCoefficients_id] at hx'
  refine ⟨e ∘ x, hx', ?_⟩
  intro y hy
  have hy' : system'.IsSolution (e.symm ∘ y) := hy.mapCoefficients e.symm.toMonoidHom
  funext i
  have h := congrArg e (congrFun (huniq _ hy') i)
  simpa only [Function.comp_apply, MulEquiv.apply_symm_apply] using h

end HasUniqueBalancedSolutions

/-- Homological locality is preserved by group isomorphisms between universes. -/
theorem isHZLocal_iff_of_mulEquiv {K : Type u} {L : Type v} [Group K] [Group L] (e : K ≃* L) :
    IsHZLocal K ↔ IsHZLocal L := by
  constructor
  · intro h
    exact ((h.hasUniqueBalancedSolutions.changeIndexUniverse).of_mulEquiv e).isHZLocal
  · intro h
    exact ((h.hasUniqueBalancedSolutions.changeIndexUniverse).of_mulEquiv e.symm).isHZLocal

/-- A group remains integrally homologically local when raised to another universe. -/
theorem isHZLocal_ulift_iff {K : Type u} [Group K] :
    IsHZLocal (ULift.{v} K) ↔ IsHZLocal K :=
  isHZLocal_iff_of_mulEquiv MulEquiv.ulift

end HZFormalization

