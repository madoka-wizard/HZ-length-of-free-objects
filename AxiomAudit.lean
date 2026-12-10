import WreathLength
import WreathLength.PaperFacts
import Lean.Util.CollectAxioms

/-! # Axiom audit

The default build rejects every axiom outside Lean's standard foundational axioms.
-/
open Lean in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in #[
      ``WreathLength.length_lower_bound,
      ``WreathLength.free_to_wreath_image_nontrivial,
      ``WreathLength.detecting_pairs,
      ``HZFormalization.FreeToWreath.detect_pair,
      ``WreathLength.Paper.free_completion_comparison,
      ``WreathLength.Paper.exterior_coefficients] do
    let axioms ← collectAxioms declaration
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {declaration}"
    logInfo m!"{declaration}: {axioms}"
