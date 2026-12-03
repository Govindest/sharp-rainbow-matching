# Independent audit of the four-family leading coefficient

The audited claim is \(c(n,4,3)=5n+O(1)\), in the strict progression convention, with eventual constant term at least \(-4\). The count does not decide the additive term or individual finite offsets.

## Coverage

Assume a saturated trace realizes a coefficient at least six. Its box truncation is admissible. In each color \(i\), a non-full family either has exactly \(i\) singleton fixings and needs at least \(6+e_i\) pairs avoiding them, or has more than \(i\) singleton fixings. Here \(e_i\) counts cross-part pairs among the singletons. There cannot be fewer than \(i\) singletons since that would give a negative quadratic term in the adjusted size. A full family is slack and can be restricted to \(i+1\) initial-segment singletons. A slack non-full family can also be restricted to \(i+1\) by trimming the three initial segments. These restrictions preserve admissibility.

If the first color has any singleton box after this step, replace its options by the six boxes fixing a lowest-level singleton in one part and one of the three available levels in either other part. These boxes all lie in the retained singleton box, so every proposed rainbow would also have existed before. The first color is now tight with six pairs. Otherwise it is already tight and needs at least six pairs. Within each residual two-part rectangle, downward closure gives a pair ideal. Lowering to a singleton-covered endpoint is irrelevant because that endpoint lies outside the residual rectangle. Removing maximal elements from the disjoint union of the residual rectangle orders reduces each list to its required size without violating downward closure or creating a rainbow.

The original checker uses common permutations of the parts; this normalization preserves all color labels, fixed-size ideal conditions, and disjointness. A weakly decreasing row-length sequence enumerates each residual ideal once. The first-pair Hall test excludes a candidate only when three remaining singleton sets have distinct representatives. The two-pair Hall test likewise checks that the remaining two singleton sets have distinct representatives and that the pairs are disjoint. In the final depth-first test, an existing rainbow persists under every extension of its option lists. These prunings are sound. Sorting the option lists by size just changes traversal order.

## Independent replay method

The independent verifier uses all 3,168 labelled profiles, without quotienting by part order. For each prescribed pair count it chooses all subsets of the relevant pairs and tests immediate predecessor membership, rather than using row lengths. It performs direct disjoint-choice tests at each depth and does not use the original Hall pruning. It tested 453,024 profile and first-color pairs, then 15,411,855 partial assignments, of which 13,450,623 were complete. Assignments pruned earlier are covered by monotonicity. No obstruction survived. The original checker also reproduced all five recorded counts and showed zero obstructions.

The lower construction has first-family size \(5n-4\) and other sizes \(4n^2-5n+2\). The smallest adjusted size among the other families exceeds \(5n-4\) for \(n\ge10\), since the difference is \(n^2-10n+6\). Four chosen tuples would need five distinct distinguished vertices, so the families are cross-dependent. This gives the matching leading coefficient and \(B\ge-4\) in the eventual expression \(5n+B\).

[Original argument and checker](FOUR_THREE_LEADING.md) · [Independent verifier](../manuscript/replay/four_three_independent.py) · [Independent output](../manuscript/replay/four-three-independent.expected.txt)
