# Sharp rainbow matching offsets

For three families of tuples in \([n]^3\), choose one tuple per family so that the three chosen entries in each coordinate are distinct. The least nonnegative integer \(c\) guaranteeing such a choice under the strict size conditions \(|\mathcal F_i|>c+i n^2\), for \(i=0,1,2\), is \(6,8,12\) at \(n=3,4,5\), and \(3n-2\) for every \(n\ge6\). This is the full three-family, three-part specialization of the published minimum-offset question. [Kupavskii–Popova, Problem 24](https://arxiv.org/html/2502.03105v2#S8) · [Saengrungkongka, Open Question 1.3](https://doi.org/10.1016/j.ejc.2026.104432)

- [Manuscript](manuscript/sharp-rainbow-offsets.pdf) and [exact computational replays](manuscript/README.md).
- [Lean statement of record](palomar/Challenge.lean) and [proved solution](palomar/Solution.lean).
- [Independent local Lean 4.33.1 rebuild](verification/clean-package-replay.log) and [Palomar toolchain port status](verification/PALOMAR.md).
- [Scope and literature comparison](research/FLAGSHIP_LITERATURE.md). The exact evaluation has no earlier match in the sources reviewed. Priority remains provisional.

The generalization notes give eventual integer polynomiality for fixed parameters, an exact rank-two optimization for the leading coefficient, an independently checked eventual slope of five at four families and three parts, and explicit four-part and general lower constructions. Their scope and verification level are recorded individually. The single compared declaration concerns just the exact three-family, three-part threshold.

## Reproduction

The release includes a [standalone Lean 4.33.1 source archive](verification/rainbow-flagship-reproducibility.zip) with a pinned manifest, Python scripts, and an axiom-checking replay. Its clean verification uses only `propext`, `Classical.choice`, and `Quot.sound`. The separate `palomar` project is pinned to Lean 4.36.0 and is organized for a public hosted Comparator preflight. See [verification details](verification/PALOMAR.md) for which checks have run.

Govind Ramanan directed the investigation. OpenAI models contributed substantively to mathematical discovery, proof development, the Lean formalization, exact computational reconstruction, verification, literature comparison, and writing. Independent computational and AI-assisted checks are identified in the manuscript. Independent expert feedback, priority confirmation, and publication acceptance are pending.

The proposed repository licence is [Apache-2.0](LICENSE).
