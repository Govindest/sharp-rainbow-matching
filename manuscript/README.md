# Sharp asymmetric rainbow matching thresholds

The manuscript proves the exact strict offset for three families in three parts, a structural upper bound for three families in any fixed dimension, and a general reduction for the leading coefficient. The source, compiled PDF, and independent exact reproducers are collected here. This is a manuscript for review. Authorship and final publication approval remain pending.

## Replay the numerical certificate

The two implementations use only the Python 3 standard library. The first builds ideals from monotone height tables and uses a cofinal filter on mask order. The second constructs ideals from immediate predecessors, generates all 216 labelled matchings, and checks every unordered pair of ideals in both orientations against its maximal third family. The second checker also verifies concrete ambient lower examples at $n=3,\ldots,8$. Both implementations give finite-case maxima $6,8,12$. The polynomial certificate has zero failures and covers every $n\ge6$. The structural proof in the manuscript separately handles the entire infinite range.

```sh
cd replay
python3 verify_progression.py
python3 independent-replay.py
```

The scripts raise an error on a discrepancy. The retained outputs are `replay/original.expected.txt` and `replay/independent.expected.txt`. Use ordinary Python without `-O`, since both scripts use assertions.

For the supplemental four-family, three-part leading coefficient, run the optimized and independently implemented checkers from `replay/`.

```sh
python3 leading_four_three.py
python3 four_three_independent.py
```

The independent replay covers all 3,168 labelled profiles and can take about a minute. Its output and the optimized output are retained next to the scripts. The certificate establishes the eventual slope of five. The eventual additive constant and the exact thresholds at individual sizes remain open.

The improved four-part lower construction has a short box proof in the manuscript. For a finite replay of its sizes and absence of rainbows at part sizes 6, 7, and 8, and of the four-family improvement at part size 10, run `python3 replay/verify_coloop_witness.py` from here.

## Build the manuscript

```sh
tectonic --keep-logs sharp-rainbow-offsets.tex
```

Tectonic may fetch the standard LaTeX packages on its first run. The build uses no external bibliography or graphics. SHA-256 hashes for the source, PDF, and replay files are in `SHA256SUMS`.

## Verification scope

The finite certificate is replayed by two separately implemented integer-arithmetic programs. The [exact theorem](../palomar/Solution.lean) builds in Lean 4.36.0 with only the three standard axioms. See the [verification record](../verification/PALOMAR.md) for the separate reproducibility package pinned to Lean 4.33.1.

The source comparison and priority audit are in the [research notes](../research/PRIORITY_MATRIX.md). Substantive AI assistance contributed to discovery, mathematics, computation, formalization, literature review, and drafting.
