# Verification

The exact three-family, three-part statement is proved in
[Solution.lean](../palomar/Solution.lean). The separate
[Challenge.lean](../palomar/Challenge.lean) is the intentionally unproved
specification supplied to Comparator. It imports Mathlib and has the same
statement as the solution. The proof target has no dependence on `sorryAx`.

- The [Lean 4.33.1 standalone source archive](rainbow-flagship-reproducibility.zip)
  includes its original pinned Mathlib manifest, proof files, and replay script.
  The [clean rebuild](clean-package-replay.log) records the proof's axiom audit.
- The [Lean 4.36.0 port](../palomar/) is pinned through
  [lean-toolchain](../palomar/lean-toolchain) and
  [lake-manifest.json](../palomar/lake-manifest.json). Locally,
  `lake build Challenge Solution` passes and the solution's `#print axioms`
  reports only `propext`, `Classical.choice`, and `Quot.sound`.
  The [build log](palomar-comparator-build.txt) includes upstream deprecation
  warnings and the expected placeholder warning for the challenge module.
- [Two independent integer-arithmetic certificate replays](../manuscript/README.md)
  cover the finite checks and extremal witnesses. See the
  [priority audit](../research/PRIORITY_MATRIX.md) for attribution.

The manual hosted
[preflight workflow](../.github/workflows/palomar-preflight.yml)
uses Palomar's pinned reusable workflow and
[comparator configuration](../palomar/comparator.json). It requires the
public repository snapshot and an approved declaration. Hosted Comparator
verification, NanoDa and con-ron reports, intake, and editorial review
are pending. The local logs contain no registry acceptance or priority ruling.
