# v1.0.0 — Exact three-family, three-part rainbow matching threshold

This release gives the full proof for every integer part size \(n\ge3\), including the compressed trace reduction, exact finite certificates, and constructions attaining the threshold. See the [manuscript](manuscript/sharp-rainbow-offsets.pdf), [Lean statement and proof](palomar/Solution.lean), and [independent replays](manuscript/README.md).

The repository includes [the pinned Lean 4.33.1 package](verification/rainbow-flagship-reproducibility.zip) and a separate Lean 4.36.0 Comparator project. The [verification record](verification/PALOMAR.md) gives the scope of the checks. The research notes include general asymptotic results and conditional extensions with their separate evidence. The published shifting and saturation reductions and earlier extremal construction are credited in the [priority audit](research/PRIORITY_MATRIX.md).

Govind Ramanan directed the research. OpenAI models contributed substantively to discovery, proof development, computation, Lean formalization, verification, literature review, and writing. Mathematical priority and independent expert review are pending.
