# The Connes metric obstruction for binary wreath products

[Klisse's Question 3.5](https://arxiv.org/html/2608.12080v1) concerns
every finite symmetric generating set of the binary wreath product over
a non-elementary word-hyperbolic base.

| Lean module | Verified statement | Scope |
| --- | --- | --- |
| [LengthOperatorDomain.lean](Lean/LengthOperatorDomain.lean) | isLengthCommutator_of_delta | Actual maximal diagonal domain and bounded commutator identity |
| [Q35ConnesMetric.lean](Lean/Q35ConnesMetric.lean) | binaryConnes_topology_ne_weakStar_of_quadratic_growth | Nonmetricity for the extended Connes distance under quadratic lower growth |
| [Q35ConnesGrowth.lean](Lean/Q35ConnesGrowth.lean) | klisseQ35_of_free_embedding | Nonmetricity for every finite symmetric generating set of the binary wreath product given an embedding of the free group of rank two into the base |

The remaining input for the exact wording of Question 3.5 is the
geometric theorem that every non-elementary word-hyperbolic group
contains a free subgroup of rank two. The statements above use only
the standard Lean axioms.

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan), Git, and Python 3.10 or later.
From this directory run:

    python verify.py --fetch-cache

The command initializes the pinned Lake dependencies, downloads the required
Mathlib build artifacts, rebuilds the included proof modules one at a time,
and checks the axiom reports for the listed final statements. The per-module
timeout is one hour. Reuse an existing dependency cache with `python verify.py`.
The Lake project also exposes the source modules for use in a Lean editor.

The package pins Lean 4.30.0 and Mathlib commit
`c5ea00351c28e24afc9f0f84379aa41082b1188f`. The transitive dependency revisions
are in `lake-manifest.json`.
