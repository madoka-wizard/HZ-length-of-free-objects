# Proof map

Write $W=\mathbb Z\wr\mathbb Z$, let $F$ be free on a lamp and a shift, and
let $L$ denote integral homological localization. Put
$Q_0=LF$ and $Q_{k+1}=\gamma_\omega(Q_k)$.

## Residuals and the reduction

1. Every $Q_k$ is local, and $Q_k\subseteq\gamma_{\omega^k}(LF)$.
   This is proved in
   [IteratedResidual](../HZFormalization/IteratedResidual.lean) and
   [IteratedResidualLocality](../HZFormalization/IteratedResidualLocality.lean).
2. The pair induction produces two elements of $Q_{k+1}$ whose images are the
   coordinate vectors of a two-dimensional Ore-fraction module. The detector is
   defined on $LW$, with depth $\omega^{k+1}\cdot2$.
3. A nontrivial detected image gives a nontrivial image of every positive lower
   central term below $\omega^\omega$.
4. Lift the two standard generators through the given epimorphism. Functoriality
   gives a commuting triangle of localizations. The detected elements survive in
   the iterated residuals of the intermediate localization, so the existing
   residual-length criterion proves the bound.

The last step uses
[`iteratedResidual_map_le`](../HZFormalization/LowerCentralUniverse.lean) and
[`localizationMapAcross_comp`](../HZFormalization/LocalizationUniverse.lean).
Universe transport is confined to the latter general interface.

## Pair induction

| Step | Source |
| --- | --- |
| Standard map, local residuals, detection predicate | [Setup](../HZFormalization/FreeToWreath/Setup.lean) |
| Initial completed relation and pair | [Base](../HZFormalization/FreeToWreath/Base.lean) |
| Prescribed lift of a pair | [Successor](../HZFormalization/FreeToWreath/Successor.lean) |
| Extraction and induction | [Induction](../HZFormalization/FreeToWreath/Induction.lean) |
| Nontrivial images and the unrestricted bound | [Theorem](../HZFormalization/FreeToWreath/Theorem.lean) |

The source of the witnesses is retained throughout. A map out of the localized
free group is not substituted for the required map out of the localized wreath
product. The Lean index starts at zero: level `k` detects `Q (k + 1)`.

## Shared coefficient argument

The coefficient extension uses the exterior square of the Ore division ring.
Its cocycle is one half of the exterior product. A projective coefficient cover
supplies the lift and a nonzero leading term. Balanced binary recurrences give
uncountably many images. Two linear forms kill the cocycle coefficients and
normalize two images to the coordinate vectors.

The source-controlled argument occurs once in
[`oreDetectionStep_of_filteredLift_along`](../HZFormalization/OreDetectionStep.lean).
Its coefficient data are bundled in
[`OreDetectionCoefficients`](../HZFormalization/OreDetectionCoefficients.lean).
The successor coefficient construction is in
[InsertionOreResidualDetection](../HZFormalization/InsertionOreResidualDetection.lean).
Prescribed pair lifting and completed surface relations are shared by all source
maps; they are not reproved in the free-to-wreath specialization.

## Algebraic support

- [PartialCoordinateProjectivity](../HZFormalization/PartialCoordinateProjectivity.lean)
  proves projectivity by clearing coordinate denominators and solving finite
  systems in finite free retracts.
- [FractionExteriorProjectivity](../HZFormalization/FractionExteriorProjectivity.lean)
  obtains the exterior square as a projective direct summand of the tensor square.
- [InsertionProjectiveCover](../HZFormalization/InsertionProjectiveCover.lean)
  supplies the filtered cover and its injective degree-zero map on coinvariants.
- [InsertionTorsionFree](../HZFormalization/InsertionTorsionFree.lean) proves that
  insertion modules embed in their Ore scalar extensions.
- [RationalOreTowerVectorLifting](../HZFormalization/RationalOreTowerVectorLifting.lean)
  proves the lifting bound by induction on the tower.

The proof uses finite filtration estimates for the binary recurrence. It does not
require interpreting its initial value as a convergent infinite sum. The surface
comparison uses rational exponential coordinates, with the shift acting by
$\exp(X)$; the augmentation coordinate is $\exp(X)-1$.
