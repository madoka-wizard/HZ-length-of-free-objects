import HZFormalization.CoordinateTensorInjection
import HZFormalization.InsertionTensorMoments

/-! # Symbols of the lamp coefficients in Lemma 6.12 -/

namespace HZFormalization

open scoped TensorProduct BigOperators nonZeroDivisors

noncomputable section

attribute [local instance] OreTowerStage.oreSet

variable (C : OreTowerStage.{0})

local notation "D" => C.Fraction
local notation "L" => Multiplicative C.Fraction
local notation "F" d => GroupPowerFraction C.carrier (Fin d)
local notation "S" => MonoidAlgebra ℚ C.successor.carrier

/-- The symbol of a lamp element in degree `d` is the product of its copies in all `d` coordinates. -/
def insertionLampPower (d : ℕ) (p : D) : F d :=
  coordinateFractionTensor C.carrier d (PiTensorProduct.tprod ℚ (fun _ : Fin d => p))

/-- The symbol map for the rational weights on the lamp group. -/
def insertionLampSymbol (d : ℕ) : (L →₀ ℚ) →ₗ[ℚ] F d :=
  Finsupp.linearCombination ℚ (fun p : L => insertionLampPower C d p.toAdd)

@[simp] theorem insertionLampSymbol_single (d : ℕ) (p : L) (q : ℚ) :
    insertionLampSymbol C d (Finsupp.single p q) = q • insertionLampPower C d p.toAdd :=
  Finsupp.linearCombination_single ℚ q p

/-- The tensor moment and the coordinate embedding separate all nonzero lamp coefficients. -/
theorem exists_nonzero_insertionLampSymbol (c : L →₀ ℚ) (hc : c ≠ 0) :
    ∃ d : ℕ, insertionLampSymbol C d c ≠ 0 := by
  classical
  let e := c.support.equivFin.symm
  let p (i : Fin c.support.card) : D := (e i).val.toAdd
  let a (i : Fin c.support.card) : ℚ := c (e i).val
  have hp : Function.Injective p := Multiplicative.toAdd.injective.comp (Subtype.val_injective.comp e.injective)
  have ha : a ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hc
    have hz := congrFun h (e.symm ⟨j, hj⟩)
    exact (Finsupp.mem_support_iff.mp hj) (by simpa only [a, e.apply_symm_apply, Pi.zero_apply] using hz)
  obtain ⟨d, hd⟩ := exists_nonzero_diagonalTensorMoment p hp a ha
  refine ⟨d, ?_⟩
  have he : (∑ i : Fin c.support.card, a i • insertionLampPower C d (p i)) = insertionLampSymbol C d c := by
    calc
      _ = ∑ j : c.support, c j.val • insertionLampPower C d j.val.toAdd :=
        Fintype.sum_equiv e (fun i => a i • insertionLampPower C d (p i))
          (fun j : c.support => c j.val • insertionLampPower C d j.val.toAdd) (fun _ => rfl)
      _ = insertionLampSymbol C d c := by
        rw [insertionLampSymbol, Finsupp.linearCombination_apply, Finsupp.sum, Finset.univ_eq_attach]
        exact Finset.sum_attach c.support (fun q => c q • insertionLampPower C d q.toAdd)
  intro hzero
  apply hd
  apply coordinateFractionTensor_injective C.carrier (d : ℕ)
  rw [map_sum, map_zero]
  simp only [map_smul]
  exact he.trans hzero

/-- View a successor-group coefficient as finitely many lamp coefficients indexed by the quotient group. -/
def insertionLampSlices : S ≃ₗ[ℚ] C.carrier →₀ L →₀ ℚ :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).trans
    ((Finsupp.domLCongr (SemidirectProduct.equivProd.trans (Equiv.prodComm L C.carrier))).trans
      (Finsupp.curryLinearEquiv ℚ))

@[simp] theorem insertionLampSlices_single (b : C.successor.carrier) (q : ℚ) :
    insertionLampSlices C (MonoidAlgebra.single b q) = Finsupp.single b.right (Finsupp.single b.left q) := by
  classical
  simp only [insertionLampSlices, LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_apply]
  change ((Finsupp.domLCongr (SemidirectProduct.equivProd.trans (Equiv.prodComm L C.carrier)))
    (Finsupp.single b q)).curry = _
  rw [Finsupp.domLCongr_single, Finsupp.curry_single]
  rfl

/-- The finitely supported family of degree-`d` symbols for a successor-group coefficient. -/
def insertionSymbolFamily (d : ℕ) : S →ₗ[ℚ] C.carrier →₀ F d :=
  (Finsupp.mapRange.linearMap (insertionLampSymbol C d)).comp (insertionLampSlices C).toLinearMap

@[simp] theorem insertionSymbolFamily_apply (d : ℕ) (r : S) (g : C.carrier) :
    insertionSymbolFamily C d r g = insertionLampSymbol C d (insertionLampSlices C r g) := rfl

@[simp] theorem insertionSymbolFamily_single (d : ℕ) (b : C.successor.carrier) (q : ℚ) :
    insertionSymbolFamily C d (MonoidAlgebra.single b q) =
      Finsupp.single b.right (q • insertionLampPower C d b.left.toAdd) := by
  classical
  change Finsupp.mapRange (insertionLampSymbol C d) (map_zero _) (insertionLampSlices C (MonoidAlgebra.single b q)) = _
  rw [insertionLampSlices_single, Finsupp.mapRange_single, insertionLampSymbol_single]

theorem exists_nonzero_insertionSymbolFamily (r : S) (hr : r ≠ 0) :
    ∃ d : ℕ, insertionSymbolFamily C d r ≠ 0 := by
  have h : insertionLampSlices C r ≠ 0 := fun h =>
    hr ((insertionLampSlices C).injective (h.trans (map_zero _).symm))
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr h
  obtain ⟨d, hd⟩ := exists_nonzero_insertionLampSymbol C _ (Finsupp.mem_support_iff.mp hg)
  exact ⟨d, fun hzero => hd (congrArg (fun f : C.carrier →₀ F d => f g) hzero)⟩

end
end HZFormalization
