# HZ-length and integral wreath quotients

This project proves

$$
G \twoheadrightarrow \mathbb Z\wr\mathbb Z
\quad\Longrightarrow\quad
\omega^\omega\leq \ell_{H\mathbb Z}(G).
$$

No finite-generation assumption is imposed on the source group. The proof detects
nontrivial images of the lower central series of the localized rank-two free group
in the localization of the integral wreath product.

Lean **4.29.0** and Mathlib commit
`8a178386ffc0f5fef0b77738bb5449d50efeea95` are pinned in the Lake configuration.
Mathlib is the only external Lean dependency.

## Build

Install [Elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get
lake build
```

The default build includes the public statements and `AxiomAudit.lean`.
The audit rejects every axiom except `propext`, `Classical.choice`, and
`Quot.sound`. The source contains no `sorry`, `admit`, or additional axioms.

## Main results

The public statements are compiled in
[`WreathLength/MainResults.lean`](WreathLength/MainResults.lean).

| Result | Lean declaration |
| --- | --- |
| The unrestricted length bound | `WreathLength.length_lower_bound` |
| Nontrivial image at every positive stage below the bound | `WreathLength.free_to_wreath_image_nontrivial` |
| Detecting pairs with witnesses in the free source | `WreathLength.detecting_pairs` |

```lean
import WreathLength
open HZFormalization
open scoped Ordinal

example {G : Type u} [Group G] (π : G →* IntegralWreath)
    (hπ : Function.Surjective π) :
    (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≤ hzLength G :=
  WreathLength.length_lower_bound π hπ
```

The earlier name
`HZFormalization.omega_opow_omega_le_hzLength_of_surjective_wreath`
is retained as an alias.

## Definitions

| Object | Declaration | Source |
| --- | --- | --- |
| Restricted integral wreath product | `IntegralWreath` | [WreathProduct](HZFormalization/WreathProduct.lean) |
| Integral homological locality | `IsHZLocal` | [Localization](HZFormalization/Localization.lean) |
| Constructed localization | `LocalizationGroup`, `localizationUnit` | [LocalizationConstruction](HZFormalization/LocalizationConstruction.lean) |
| HZ-length | `hzLength` | [LocalizationConstruction](HZFormalization/LocalizationConstruction.lean) |
| Transfinite lower central series | `lowerCentral` | [LowerCentral](HZFormalization/LowerCentral.lean) |
| Iterated nilpotent residual | `iteratedResidual` | [IteratedResidual](HZFormalization/IteratedResidual.lean) |
| Standard free-to-wreath map | `FreeToWreath.epimorphism` | [Setup](HZFormalization/FreeToWreath/Setup.lean) |

The convention is that the first positive lower central term is the whole group.
Element commutators in the paper are inverse-first. The free generator
`surfaceFreeX` maps to the lamp and `surfaceFreeY` to the shift.

## Proof and development

The [proof map](docs/Proof.md) describes the mathematical dependencies.
The [development notes](docs/Development.md) give focused and offline checks.
Public imports contain no audit commands.

The local article and the supplied proof PDF are in `paper/`, which is excluded
from Git. The article uses local source badges. Its build script can later replace
the local links by links to a published GitHub revision.
