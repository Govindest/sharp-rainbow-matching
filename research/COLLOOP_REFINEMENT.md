# A coloop refinement of the balanced two-hit obstruction

## Four families and three parts

For \(n\ge10\), the corresponding strict offset for four families and three parts satisfies
\[
c(n,4,3)\ge5n-3.
\]
This strictly exceeds the balanced two-hit lower bound \(5n-4\).

Put the four distinguished vertices at levels \(1,2\) in coordinate \(V\), level \(1\) in coordinate \(U\), and level \(1\) in coordinate \(W\). Write \(S\) for this set, and \(v\) for level \(1\) in \(V\). The first family consists of the two-hit family on \(S\) and the extra tuple \((1,2,2)\). The second family contains the \(v\)-strip. Outside it, take tuples hitting at least two vertices of \(S\setminus\{v\}\), or hitting at least one such vertex and also level 2 in \(U\) or \(W\). The last two families are each all tuples hitting \(S\).

After choosing disjoint tuples in the first two families, at least three vertices of \(S\) have been used. For a first tuple from the two-hit family this follows because the second always hits \(S\). For the extra tuple, the second must avoid \(v\) and the level-2 vertices of \(U,W\), so it hits at least two vertices of \(S\setminus\{v\}\). A rainbow would therefore need at least five vertices of \(S\). The first size is \(5n-3\). Outside the \(v\)-strip the second size is \(7n-10\): at \(V=2\) it has \(4n-4\) choices, and at each larger \(V\) it has the three pairs \((1,1),(1,2),(2,1)\) in \(U,W\). Each last family has size \(4n^2-5n+2\), so the last adjusted size is \(n^2-5n+2\). Both adjusted sizes are at least \(5n-3\) for \(n\ge10\).

The independent finite replay at \(n=10\) found family sizes \(47,160,352,352\) and checked all \(3{,}087\) disjoint first/second pairs, with no compatible pair of choices from the last two families. [Replay script](../manuscript/replay/verify_coloop_witness.py) · [Replay log](../manuscript/replay/four-part-witness.expected.txt)

## General coloop construction

Let \(s\ge3,k\ge3\), and let \(S\) be a balanced set of \(s\) distinguished vertices distributed across the parts at the lowest levels, with \(d_j\) vertices in part \(j\). Choose three distinct parts \(V,W,Q\) and a distinguished level \(v\) in \(V\). In each of \(W,Q\) choose a nondistinguished level \(w',q'\). Use the following families:

1. All tuples hitting \(S\) at least twice, together with the box fixing \(v,w',q'\).
2. The \(v\)-strip, together with all tuples hitting \(S\setminus\{v\}\) at least twice or hitting it once and hitting one of \(w',q'\).
3. All remaining families are the one-hit family on \(S\).

The same hit-count proof excludes a rainbow. The contribution of the added box beyond the balanced two-hit family is
\[
\prod_{j\notin\{V,W,Q\}}(n-d_j).
\]
Outside the \(v\)-strip, the leading coefficient of the second family's size at degree \(k-2\) is the number of legal pairs in \(S\setminus\{v\}\) plus \(s-1-d_W+s-1-d_Q\). Distinct pair boxes intersect in at most \(n^{k-3}\) tuples, so this coefficient is exact. Its excess over the leading coefficient \(B_k(s)\) of the first family is \(s-2+d_V-d_W-d_Q\). If this number is positive, then for fixed \(s,k\) and sufficiently large \(n\) the first family limits the adjusted progression: every later one-hit family has adjusted size of order at least \(n^{k-1}\).

For balanced counts with \(V\) chosen largest and \(W,Q\) smallest, the excess is positive whenever \(s\ge4,k\ge3\). For \(s=4,k=3\) the counts \((2,1,1)\) give excess \(2\); in the remaining \(s\ge4,k\ge3\) cases positivity follows either from \(s\ge5\) and \(\lceil s/k\rceil\le s-3\), or from counts \(1,1,1,1\) and zeros at \(s=4,k\ge4\). The excess is positive also for \(s=3,k\ge4\) by taking \(V,W\) occupied and \(Q\) empty. Thus these parameter ranges have an eventual strict lower bound larger than the balanced two-hit cutoffs. Any general exact theorem needs to accommodate the coloop mechanism.

The box and its compatible second family refine the published distinguished-vertex obstruction. The bounds here are comparisons with that explicit balanced witness. Priority for the refinement and comparisons with other lower bounds remain under review. [Kupavskii–Popova, Claims 7–8](https://arxiv.org/html/2502.03105v2#S2) · [Four-part specialization](FOUR_PART_LOWER.md)
