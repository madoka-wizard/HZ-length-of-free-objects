# HZ-length and integral wreath quotients

For a group $G$, let $\ell_{H\mathbb Z}(G)$ denote the length of the transfinite
lower central series of its integral homological localization $LG$.

This project proves

$$
G \twoheadrightarrow \mathbb Z\wr\mathbb Z
\quad\Longrightarrow\quad
\omega^\omega\leq \ell_{H\mathbb Z}(G).
$$

In particular, for every nonabelian free group $F$ and every nonabelian free
metabelian group $M$,

$$
\ell_{H\mathbb Z}(F)\geq\omega^\omega,\qquad
\ell_{H\mathbb Z}(M)\geq\omega^\omega.
$$

Machine-generated companion to the formalization, intended to make the Lean proof
human-readable: [hz-length-wreath.pdf](paper/hz-length-wreath.pdf).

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

The article is in `paper/`. Its Lean badges link to the corresponding declarations
at a fixed GitHub revision.
