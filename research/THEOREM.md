# Sharp three-color rainbow matching thresholds

For each integer \(n\ge3\), let \(A_0,A_1,A_2\subseteq[n]^3\). A rainbow matching is a choice \(x_i\in A_i\) such that the three entries in each coordinate are distinct. The least integer \(c\ge0\) for which \(|A_i|>c+i n^2\) for all \(i\) implies a rainbow matching is

\[
c(n,3,3)=
\begin{cases}
6& n=3,\\
8& n=4,\\
12& n=5,\\
3n-2& n\ge6 .
\end{cases}
\]

This answers the three-color, three-part specialization of the published minimum-offset question for every part size. The equivalent least offsets when the hypotheses use \(|A_i|\ge c+i n^2\), or feasible exact sizes, are one larger. [Problem 24](https://arxiv.org/html/2502.03105v2#S8) · [Published Open Question 1.3](https://doi.org/10.1016/j.ejc.2026.104432) · [Priority audit](PRIORITY.md)

## Sharp examples

For \(n=3,4\), take the three families specified by \(x_1=1,\ x_2\le2\); by \(x_1=1\) or \(x_1=2,\ x_2\le2\); and by \(x_1\le2\) or \(x_2\le2\), respectively. A disjoint pair from the first two families exhausts values \(1,2\) in the first two coordinates, so cannot be completed by the third family. The adjusted minimum is \(2n\).

At \(n=5\), take the families specified below.

| Family | Predicate | Size |
| --- | --- | ---: |
| \(A_0\) | \(x_1=x_3=1\) or \(x_1\le2,\ x_2=1\) | 14 |
| \(A_1\) | \(x_1=1\), or \(x_1=2\) with \(x_2=1\) or \(x_3=1\), or \(x_1\ge3\) with \(x_2=x_3=1\) | 37 |
| \(A_2\) | \(x_1\le2\) or \(x_2=1\) | 65 |

If an \(A_1\) tuple has \(x_1\ge3\), its other two entries meet every \(A_0\) tuple. Otherwise a rainbow must use first coordinate at least 3 in \(A_2\), so its second coordinate is 1. Avoiding it forces the \(A_0\) tuple to have first and third coordinates both 1. Its potential partner in \(A_1\) then has first coordinate 2 and meets one of those tuples. The adjusted minimum is \(12\).

For \(n\ge6\), let \(A_0\) contain the triples with at least two entries 1 and let \(A_1=A_2\) contain the triples with at least one entry 1. A rainbow would need four 1s across only three coordinates. The sizes are \(3n-2\) and \(3n^2-3n+1\) twice. The last role has surplus \(n^2-6n+3>0\) at the \(3n-2\) offset, so the first family is limiting. This extends the earlier two-hit/one-hit construction across all three parts. [Earlier construction, Claim 7](https://arxiv.org/html/2502.03105v2#S2)

## Exhaustive upper comparison

Simultaneous coordinate shifts preserve sizes and the absence of a rainbow. For each shift, a rainbow created by the shift contains a unique moved tuple. Undo its move. If the old level is occupied by another tuple, that tuple's replacement at the lower level was already in its own family. Swapping the two entries reconstructs a rainbow before shifting. Effective shifts lower the total sum of entries, so they reach downsets.

Rank each coordinate of a selected rainbow across the three tuples. Entries weakly decrease and remain disjoint, so a rainbow in downsets exists exactly when it exists in their traces on \([3]^3\). For an ideal \(D\) in the trace, the largest extension is its inverse image under the coordinatewise clamp at 3. The extension size is \(\sum_{x\in D}(n-2)^{|\{j:x_j=3\}|}\). The published saturation lemma also gives this reduction. [Saengrungkongka, §3](https://arxiv.org/html/2508.07331v3#S3)

For two fixed trace ideals, a disjoint pair uniquely determines its missing tuple. The set of missing tuples is an upset: increasing a missing coordinate can be achieved by decreasing the corresponding used coordinate of one of the first two selected tuples. The complement therefore gives the maximal third ideal. Enumerating all unordered pairs, checking both assignments to the first two roles and using their common maximal third ideal, covers every failure in the labelled problem.

The independent replay generates ideals by membership decisions using immediate predecessors, and computes missing tuples from the 216 labelled rainbow matchings. The 480,690 pairs give maxima \(6,8,12\) for the minimum adjusted size at \(n=3,4,5\). For general \(n\), put \(t=n-5\). In every comparison at least one role has all coefficients nonpositive after subtracting \(3n-2+r n^2\), where \(r\in\{0,1,2\}\) is that role's index. The coefficientwise comparison is valid for every \(t\ge0\), so it certifies the infinite range without sampling large \(n\). The finite scan is independently reproducible. Lean 4.33.1 verifies the entire strict threshold theorem, including compression termination, trace fiber counts, the finite upper certificate, and the sharp lower examples. The checked formal theorem uses only the three standard axioms reported in its log.

Run `python3 independent-replay.py` from this directory. [Exact replay](../manuscript/replay/independent-replay.py) · [Results](../manuscript/replay/independent.expected.txt) · [Lean shift, trace, and target](../palomar/RainbowMatching.lean) · [Checked polynomial bound](../palomar/TraceCertificateBounds.lean) · [Exact formal theorem](../palomar/RainbowExactThreshold.lean) · [Kernel receipt](../verification/rainbow-exact-threshold-replay.log) · [A wider consequence](GENERAL_OFFSET.md)

AI assistance contributed to candidate discovery, proof development, computational replay, source comparison, and Lean formalization. The result has an independent exact reconstruction. Expert review and external priority confirmation are pending.
